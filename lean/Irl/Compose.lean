module

/-
Known and unknown messages, composed (docs/tetelestai.md, "Many tries"; the outside reading of 2 December, priority 6,
and of 3 December, its priority 3).

A version 2 side lays its statements on its half of the book in order, one pad per position. A forger's try is a
statement with a tag at some position p. Two kinds of try were bounded apart until now:

  known message   : p is a position whose honest statement and tag the forger has seen (and held back). The pad
                    cancels: the try fits when hash_k(m′) = hash_k(m_p) + (t′ − t_p), at most L keys (Irl/Tries.lean).
  unknown message : p is a position the sender has not used yet, whose pad the forger has never seen. The try fits
                    for exactly one value of that pad, whatever k is: chance 1/|F|. This was argued in words.

Here they are one experiment, with honest statements, in any order and adapted as the forger likes. The unknown case
has a catch the words named: a failed try at p rules out one value of p's pad, and if the sender later uses p, its tag
turns that failure into knowledge of k. Nothing here assumes it away: p's pad is one variable of the joint space from
start to finish, used by the try when it is made and by the tag when it is sent.

  runMixed                : the run. The forger, from the statements, tags and refusals so far, either asks for the
                            sender's next statement (it takes the next position) or tries (p, m′, t′); the side retires
                            after Q failures
  count_at                : the pad lists with exactly one allowed value at place d: |pads|^m / |pads| of them
  mixed_count             : the pairs (k, rs) under which some try is accepted number at most |pads|^m·(Q − failures)·Lmax
  mac_mixed_side_life     : over GF(2^128) (2^128 keys, 2^128 pads), Q ≤ 2^16: accepted at all with probability at most
                            2^16·Lmax / 2^128, known and unknown tries mixed as the forger likes

Why the late tag costs nothing extra. The count is taken over every (k, rs) at once, so a refused unknown try is not
"forgotten" when p's tag arrives: it was charged, when made, for every (k, rs) it fits, which is |pads|^(m−1) pad lists
for each key, at most |pads|^m in all; the tag then re-indexes p's pad as before (`sum_shift`), and the pairs a later
try fits are counted afresh. A union over the tries on the all-refusal path, so no conditioning on earlier refusals is
needed.

What a try at a seen position must be: new, against that position's statement and tag (`hdiff` on m_p, m′ and
t′ − t_p); the statement itself with its own tag is not a forgery. A try at a position past the book's end is refused.
What stays outside: tries off the sender's grid (pad.js refuses them before any check), positions whose pad the forger
learned some other way (a key given up on purpose: docs/kintsugi.md), observations other than tags and refusals, and
coins of the forger's own (a mix, as in `mac_randomized_interactive_side_life`).
-/
public import Irl.Transcript

namespace Irl

@[expose] public section

/-- Whether place d of rs holds an allowed value; false past the end. -/
def atIs {α : Type} (q : α → Bool) (d : Nat) (rs : List α) : Bool :=
  match rs[d]? with
  | some r => q r
  | none => false

theorem padLists_mem_length {α : Type} (pads : List α) : ∀ (m : Nat) (rs : List α), rs ∈ padLists pads m → rs.length = m := by
  intro m
  induction m with
  | zero => intro rs h; simp [padLists] at h; simp [h]
  | succ m ih =>
    intro rs h
    simp only [padLists, List.mem_flatMap, List.mem_map] at h
    obtain ⟨r, _, rs', hrs', rfl⟩ := h
    simp [ih rs' hrs']

/-- **Exactly one allowed value at place d.** If exactly one pad passes q, the lists of m pads whose place d passes q
are |pads|^(m−1) of them (for d < m): stated as count · |pads| = |pads|^m. -/
theorem count_at {α : Type} (pads : List α) (q : α → Bool) (hq : (pads.filter q).length = 1) :
    ∀ (m d : Nat), d < m → ((padLists pads m).filter (atIs q d)).length * pads.length = pads.length ^ m := by
  intro m
  induction m with
  | zero => intro d hd; omega
  | succ m ih =>
    intro d hd
    rw [padLists, count_flatMap]
    cases d with
    | zero =>
      have hterm : ∀ r ∈ pads, ((padLists pads m).filter (fun rs => atIs q 0 (r :: rs))).length
          = if q r then pads.length ^ m else 0 := by
        intro r _
        cases hr : q r
        · simp [atIs, hr]
        · simp only [atIs, List.getElem?_cons_zero, hr, ite_true]
          have hall' : (padLists pads m).filter (fun _ => true) = padLists pads m :=
            List.filter_eq_self.mpr (fun _ _ => rfl)
          rw [hall', padLists_length]
      rw [List.map_congr_left hterm, sum_map_ite, hq, Nat.mul_one, Nat.pow_succ]
    | succ d =>
      have hterm : ∀ r ∈ pads, ((padLists pads m).filter (fun rs => atIs q (d + 1) (r :: rs))).length
          = ((padLists pads m).filter (atIs q d)).length := by
        intro r _
        have hf : (fun rs => atIs q (d + 1) (r :: rs)) = atIs q d := by
          funext rs
          simp [atIs]
        rw [hf]
      rw [List.map_congr_left hterm, sum_map_const, Nat.mul_assoc, ih d (by omega), Nat.pow_succ, Nat.mul_comm]

theorem count_at_none {α : Type} (pads : List α) (q : α → Bool) (m d : Nat) (hd : m ≤ d) :
    ((padLists pads m).filter (atIs q d)).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro rs hrs
  have hl := padLists_mem_length pads m rs hrs
  simp [atIs, List.getElem?_eq_none (by omega : rs.length ≤ d)]

theorem filter_const_false_length {α : Type} (l : List α) : (l.filter (fun _ => false)).length = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

variable {F : Type} [SimpleField F] [DecidableEq F]

/-- What the forger does next: `.inl bs` asks the sender for its next statement, bs, which takes the next position;
`.inr (p, m′, t′)` tries the forged blocks m′ with tag t′ at position p. -/
abbrev MixedMove (F : Type) := List F ⊕ (Nat × List F × F)

/-- Whether a try (p, m′, t′) is accepted. At a position the sender has used (p < the number of tags), its pad is
r_p = t_p − hash_k(m_p), and the check is hash_k(m′) + r_p = t′. At one it hasn't, the pad is the (p − used)-th of
the pads still to come, rs, and the check is the same equation with that pad; past the book's end, refused. -/
def tryAt (k : F) (stmts : List (List F)) (tags rs : List F) (p : Nat) (bs' : List F) (t' : F) : Bool :=
  if p < tags.length then
    decide (hornerFold k 0 bs' + (tags.getD p 0 + -(hornerFold k 0 (stmts.getD p []))) = t')
  else atIs (fun r => decide (hornerFold k 0 bs' + r = t')) (p - tags.length) rs

/-- The run: whether some try is accepted within n steps, with key k, the statements and tags so far, the refusals
so far, and the pads of the positions still to come. A statement takes the next pad; a try is checked while fewer than
Q have failed, and once Q have, the side is retired and the run ends. -/
def runMixed (forger : List (List F) → List F → List Bool → MixedMove F) (k : F) (Q : Nat) :
    Nat → List (List F) → List F → List Bool → List F → Bool
  | 0, _, _, _, _ => false
  | n + 1, stmts, tags, ans, rs =>
    match forger stmts tags ans with
    | .inl bs =>
      match rs with
      | [] => false
      | r :: rs' => runMixed forger k Q n (stmts ++ [bs]) (tags ++ [hornerFold k 0 bs + r]) ans rs'
    | .inr (p, bs', t') => decide (ans.length < Q) &&
        (tryAt k stmts tags rs p bs' t' || runMixed forger k Q n stmts tags (ans ++ [false]) rs)

/-- The chance, (k, rs) uniform over every key with every list of m pads, that some try is accepted in n steps. -/
def mixedProbability (keys pads : List F) (forger : List (List F) → List F → List Bool → MixedMove F) (Q n m : Nat) :
    Rat :=
  (((jointSpace keys pads m).filter (fun x => runMixed forger x.1 Q n [] [] [] x.2)).length : Rat)
    / ((jointSpace keys pads m).length : Rat)

/-- A try at a used position fits at most Lmax keys, when it is new against that position's statement and tag. -/
theorem seen_fits_le (keys : List F) (hpw : PairwiseNeq keys) (m bs' : List F) (tp t' : F) (Lmax : Nat)
    (hd : (m.length = bs'.length ∧ m ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff m.reverse 0 ∨ t' + -tp ≠ 0)
    (hl : max m.length bs'.length ≤ Lmax) :
    (keys.filter (fun k => decide (hornerFold k 0 bs' + (tp + -(hornerFold k 0 m)) = t'))).length ≤ Lmax := by
  have hfits : ∀ k ∈ keys.filter (fun k => decide (hornerFold k 0 bs' + (tp + -(hornerFold k 0 m)) = t')),
      hornerFold k 0 bs' = hornerFold k 0 m + (t' + -tp) := by
    intro k hk
    exact pad_shift_inv _ _ _ _ (of_decide_eq_true (List.mem_filter.mp hk).2)
  have := mac_offset_root_bound m bs' (t' + -tp) hd _ (pairwiseNeq_filter _ keys hpw) hfits
  omega

/-- **The count.** Known and unknown tries and honest statements, in any order, adapted as the forger likes: the pairs
(k, rs) under which some try is accepted number at most |pads|^m · (Q − failures so far) · Lmax. -/
theorem mixed_count (keys pads : List F) (hpw : PairwiseNeq keys) (hp : PairwiseNeq pads)
    (hall : ∀ x : F, x ∈ pads) (hkp : keys.length ≤ pads.length)
    (forger : List (List F) → List F → List Bool → MixedMove F) (Q Lmax : Nat) (hL : 1 ≤ Lmax)
    (hmove : ∀ stmts tags ans p bs' t', forger stmts tags ans = .inr (p, bs', t') → p < tags.length →
      (((stmts.getD p []).length = bs'.length ∧ stmts.getD p [] ≠ bs')
          ∨ coeff bs'.reverse 0 ≠ coeff (stmts.getD p []).reverse 0 ∨ t' + -(tags.getD p 0) ≠ 0)
        ∧ max (stmts.getD p []).length bs'.length ≤ Lmax) (n : Nat) :
    ∀ (m : Nat) (stmts : List (List F)) (tags : List F) (ans : List Bool), ans.length ≤ Q →
      (keys.map (fun k => ((padLists pads m).filter (runMixed forger k Q n stmts tags ans)).length)).sum
        ≤ pads.length ^ m * ((Q - ans.length) * Lmax) := by
  induction n with
  | zero => intro m stmts tags ans _; simp [runMixed, sum_map_const, filter_const_false_length]
  | succ n ih =>
    intro m stmts tags ans hans
    cases hf : forger stmts tags ans with
    | inl bs =>
      cases m with
      | zero =>
        have hk : ∀ k ∈ keys, ((padLists pads 0).filter (runMixed forger k Q (n + 1) stmts tags ans)).length = 0 := by
          intro k _
          simp [padLists, runMixed, hf]
        rw [List.map_congr_left hk, sum_map_const]
        simp
      | succ m =>
        have hk : ∀ k ∈ keys, ((padLists pads (m + 1)).filter (runMixed forger k Q (n + 1) stmts tags ans)).length
            = (pads.map (fun t => ((padLists pads m).filter
                (runMixed forger k Q n (stmts ++ [bs]) (tags ++ [t]) ans)).length)).sum := by
          intro k _
          rw [padLists, count_flatMap]
          simp only [runMixed, hf]
          exact sum_shift pads hp hall (hornerFold k 0 bs)
            (fun t => ((padLists pads m).filter (runMixed forger k Q n (stmts ++ [bs]) (tags ++ [t]) ans)).length)
        rw [List.map_congr_left hk, sum_comm]
        have hle := sum_map_le pads _ (pads.length ^ m * ((Q - ans.length) * Lmax))
          (fun t _ => ih m (stmts ++ [bs]) (tags ++ [t]) ans hans)
        rw [Nat.pow_succ, Nat.mul_comm (pads.length ^ m) pads.length, Nat.mul_assoc]
        exact hle
    | inr mv =>
      obtain ⟨p, bs', t'⟩ := mv
      by_cases hq : ans.length < Q
      · have hk : ∀ k ∈ keys, ((padLists pads m).filter (runMixed forger k Q (n + 1) stmts tags ans)).length
            ≤ ((padLists pads m).filter (fun rs => tryAt k stmts tags rs p bs' t')).length
              + ((padLists pads m).filter (runMixed forger k Q n stmts tags (ans ++ [false]))).length := by
          intro k _
          simp only [runMixed, hf, hq, decide_true, Bool.true_and]
          exact filter_or_length_le _ _ _
        have hsum := sum_map_mono keys _ _ hk
        rw [sum_map_add] at hsum
        have hrest := ih m stmts tags (ans ++ [false]) (by simp; omega)
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hrest
        -- the try itself: at most |pads|^m · Lmax pairs
        have htry : (keys.map (fun k => ((padLists pads m).filter (fun rs => tryAt k stmts tags rs p bs' t')).length)).sum
            ≤ pads.length ^ m * Lmax := by
          by_cases hp' : p < tags.length
          · obtain ⟨hd, hl⟩ := hmove stmts tags ans p bs' t' hf hp'
            have hk' : ∀ k ∈ keys, ((padLists pads m).filter (fun rs => tryAt k stmts tags rs p bs' t')).length
                = if decide (hornerFold k 0 bs' + (tags.getD p 0 + -(hornerFold k 0 (stmts.getD p []))) = t')
                  then pads.length ^ m else 0 := by
              intro k _
              unfold tryAt
              simp only [hp', ite_true]
              cases hc : decide (hornerFold k 0 bs' + (tags.getD p 0 + -(hornerFold k 0 (stmts.getD p []))) = t')
              · simp
              · simp only [ite_true]
                rw [List.filter_eq_self.mpr (fun _ _ => rfl), padLists_length]
            rw [List.map_congr_left hk', sum_map_ite]
            exact Nat.mul_le_mul_left _ (seen_fits_le keys hpw _ bs' _ t' Lmax hd hl)
          · have hk' : ∀ k ∈ keys, ((padLists pads m).filter (fun rs => tryAt k stmts tags rs p bs' t')).length
                * pads.length ≤ pads.length ^ m := by
              intro k _
              have heq : (fun rs => tryAt k stmts tags rs p bs' t')
                  = atIs (fun r => decide (hornerFold k 0 bs' + r = t')) (p - tags.length) := by
                funext rs
                unfold tryAt
                simp [hp']
              rw [heq]
              by_cases hd : p - tags.length < m
              · exact Nat.le_of_eq (count_at pads _ (pads_one pads hp hall _ t') m _ hd)
              · rw [count_at_none pads _ m _ (by omega)]
                simp
            have hpads : 0 < pads.length := List.length_pos_of_mem (hall 0)
            -- Σ_k c_k ≤ |keys| · max ≤ |pads| · (|pads|^m / |pads|) = |pads|^m
            have hmul : (keys.map (fun k => ((padLists pads m).filter (fun rs => tryAt k stmts tags rs p bs' t')).length)).sum
                * pads.length ≤ keys.length * pads.length ^ m := by
              rw [Nat.mul_comm, ← sum_map_mul_left]
              apply sum_map_le
              intro k hk
              rw [Nat.mul_comm]
              exact hk' k hk
            have h1 : (keys.map (fun k => ((padLists pads m).filter (fun rs => tryAt k stmts tags rs p bs' t')).length)).sum
                * pads.length ≤ pads.length ^ m * pads.length := by
              apply Nat.le_trans hmul
              rw [Nat.mul_comm]
              exact Nat.mul_le_mul_left _ hkp
            have h2 := Nat.le_of_mul_le_mul_right h1 hpads
            exact Nat.le_trans h2 (Nat.le_mul_of_pos_right _ hL)
        have hQ : Q - ans.length = (Q - (ans.length + 1)) + 1 := by omega
        rw [hQ, Nat.succ_mul, Nat.mul_add]
        have h3 := Nat.add_le_add htry hrest
        apply Nat.le_trans hsum
        apply Nat.le_trans h3
        apply Nat.le_of_eq
        ac_rfl
      · have hk : ∀ k ∈ keys, ((padLists pads m).filter (runMixed forger k Q (n + 1) stmts tags ans)).length = 0 := by
          intro k _
          simp [runMixed, hf, hq]
        rw [List.map_congr_left hk, sum_map_const]
        simp

/-- **Known and unknown messages, a side's whole life.** Over GF(2^128): k uniform over the 2^128 keys, the m
positions' pads drawn on their own from all 2^128 values. The forger asks for statements, sees their tags, and tries
forgeries at positions it has seen or not, in any order, each choice made from everything so far; every try at a seen
position is new against it, of at most Lmax blocks (Lmax ≥ 1); the side retires after Q ≤ 2^16 failures. Some try is
accepted with probability at most 2^16·Lmax / 2^128. -/
theorem mac_mixed_side_life (keys pads : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (hpsize : pads.length = 2 ^ 128)
    (forger : List (List F) → List F → List Bool → MixedMove F) (Q Lmax n m : Nat) (hQ : Q ≤ 2 ^ 16) (hL : 1 ≤ Lmax)
    (hmove : ∀ stmts tags ans p bs' t', forger stmts tags ans = .inr (p, bs', t') → p < tags.length →
      (((stmts.getD p []).length = bs'.length ∧ stmts.getD p [] ≠ bs')
          ∨ coeff bs'.reverse 0 ≠ coeff (stmts.getD p []).reverse 0 ∨ t' + -(tags.getD p 0) ≠ 0)
        ∧ max (stmts.getD p []).length bs'.length ≤ Lmax) :
    mixedProbability keys pads forger Q n m ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  unfold mixedProbability jointSpace
  rw [count_flatMap, List.length_flatMap]
  simp only [List.length_map, padLists_length, sum_map_const]
  have hc := mixed_count keys pads hpw hp hall (by rw [hsize, hpsize]; exact Nat.le_refl _) forger Q Lmax hL hmove n m [] [] [] (Nat.zero_le _)
  simp only [List.length_nil, Nat.sub_zero] at hc
  have hpads : 0 < pads.length := List.length_pos_of_mem (hall 0)
  have hA : 0 < pads.length ^ m := Nat.pow_pos hpads
  rw [hsize]
  have hc' : (keys.map (fun k => ((padLists pads m).filter (fun rs => runMixed forger k Q n [] [] [] rs)).length)).sum
      ≤ pads.length ^ m * (2 ^ 16 * Lmax) :=
    Nat.le_trans hc (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQ))
  have hden : (0 : Rat) < ((2 ^ 128 * pads.length ^ m : Nat) : Rat) := by
    exact_mod_cast Nat.mul_pos (Nat.two_pow_pos 128) hA
  have hcast : (((keys.map (fun k => ((padLists pads m).filter (fun rs => runMixed forger k Q n [] [] [] rs)).length)).sum
      : Nat) : Rat) ≤ (((pads.length ^ m) : Nat) : Rat) * ((2 ^ 16 * Lmax : Nat) : Rat) := by exact_mod_cast hc'
  have hstep := rat_div_le_div _ _ _ hden hcast
  apply Rat.le_trans hstep
  have hAq : ((pads.length ^ m : Nat) : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hA)
  have hDq : ((2 ^ 128 : Nat) : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos 128))
  push_cast
  push_cast at hAq hDq
  rw [rat_mul_div_mul_cancel _ _ _ hAq hDq]
  exact Rat.le_refl

end
end Irl
