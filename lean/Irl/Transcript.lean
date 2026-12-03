module

/-
Honest tags and tries together (docs/tetelestai.md, "Many tries"; the outside reading of 3 December, its first
priority: conditional secrecy across honest tags, joined to the lifetime bound).

Version 2 keeps one hash key k for a side's life and a fresh pad for each statement. The forger may ask for honest
statements of its choosing, see their tags, send tries and see each refused, in any order it likes, each choice made
from everything it has seen. IRL-011 shows that the tags of statements fixed in advance say nothing about k; the
lifetime bounds (Irl/Tries.lean, Irl/Interactive.lean) count tries against a k that is uniform. Here the two are one
experiment, and nothing is assumed in between:

  the joint space   : (k, rs), k from `keys`, rs a list of n pads drawn on their own from `pads` (all of F, once each),
                      every pair equally likely (`jointSpace`)
  the forger        : `forger tags answers`, a function of the tags and answers so far: `.inl bs` asks for statement
                      bs and gets its tag hash_k(bs) + the next pad; `.inr a` sends the try a and gets accepted or refused
  the book's cap    : once Q tries have failed, the side is retired and the run ends (pad.js's FAILURES_PER_SIDE, 2^16)

  adaptive_tags_hide_key   : messages chosen adaptively from the tags before them: for every key and every tag list,
                             exactly one list of pads gives those tags. So the tags are uniform and say nothing about k:
                             P(K = k | T = t) = P(K = k), the outside reading's statement, in counts
  sum_shift                : shifting by h permutes a complete list of pads: Σ_r g(h + r) = Σ_t g(t)
  transcript_count         : the pairs (k, rs) under which some try is accepted number at most
                             |pads|^n · Q · Lmax, honest statements and tries interleaved as the forger likes
  mac_transcript_side_life : with |keys| = 2^128 and Q ≤ 2^16: accepted at all with probability at most 2^16·Lmax/2^128,
                             the same bound as with no honest tags

What a refusal does, and what a tag does. A refused try rules out the keys it fits, and the count charges it for them
(at most Lmax each); an honest tag rules out none, because for each key exactly one pad gives it. That is the split the
reading asked to keep: honest tags under fresh pads add nothing, refusals are counted, and anything else the forger
might observe (timing, different errors, rolled-back state) is outside the model.

What the model is. A run is followed until its first accepted try, which is all the event "some try is accepted"
depends on; before that every answer is a refusal (`interactive_eq_path` says the same for tries alone). Each step
draws a pad, and a step that is a try leaves its pad unused: unused pads are uniform and seen by no one, so they change
no count's ratio. A try here moves a seen tag under that statement's own pad, as in Irl/Tries.lean: whether it fits
depends on k alone, because the pad cancels. That the forger's try names the statement whose pad it moves, and that the
code checks tries only on the sender's grid, are the protocol's (pad.js, tested), not this file's.
-/
public import Irl.Knightian

namespace Irl

@[expose] public section

/-- Every list of n pads drawn from `pads`, each drawn on its own (formal/targets' OP011.padVectors). -/
def padLists {α : Type} (pads : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => pads.flatMap (fun r => (padLists pads n).map (fun rs => r :: rs))

/-- A sum of a constant c over a list is its length times c. -/
theorem sum_map_const {α : Type} (l : List α) (c : Nat) : (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem padLists_length {α : Type} (pads : List α) (n : Nat) : (padLists pads n).length = pads.length ^ n := by
  induction n with
  | zero => simp [padLists]
  | succ n ih =>
    simp only [padLists, List.length_flatMap, List.length_map, ih, sum_map_const, Nat.pow_succ, Nat.mul_comm]

/-- Counting the filtered pairs of a product, one first element at a time. -/
theorem count_flatMap {α β γ : Type} (A : List α) (B : List β) (f : α → β → γ) (p : γ → Bool) :
    ((A.flatMap (fun a => B.map (f a))).filter p).length = (A.map (fun a => (B.filter (fun b => p (f a b))).length)).sum := by
  induction A with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_map, List.length_map]
    simp only [List.map_cons, List.sum_cons, Function.comp_def]

/-- Two sums added term by term. -/
theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- A double sum taken in the other order. -/
theorem sum_comm {α β : Type} (A : List α) (B : List β) (f : α → β → Nat) :
    (A.map (fun a => (B.map (fun b => f a b)).sum)).sum = (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
  induction A with
  | nil => simp [sum_map_const]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add]

/-- Terms each at most c add up to at most the length times c. -/
theorem sum_map_le {α : Type} (l : List α) (f : α → Nat) (c : Nat) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := h a (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Termwise ≤ gives ≤ of the sums. -/
theorem sum_map_mono {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := h a (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A sum of c where p holds, 0 elsewhere, is c times the count where p holds. -/
theorem sum_map_ite {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    (l.map (fun x => if p x then c else 0)).sum = c * (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a <;> simp [hp, ih, Nat.mul_succ] <;> omega

/-- A sum of a constant times terms. -/
theorem sum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

variable {F : Type} [SimpleField F] [DecidableEq F]

omit [DecidableEq F] in
/-- **Shifting by h permutes a complete list of pads.** Over a duplicate-free list holding every element of F,
Σ_r g(h + r) = Σ_t g(t): adding a known hash to a uniform pad gives a uniform tag. -/
theorem sum_shift (pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (h : F) (g : F → Nat) :
    (pads.map (fun r => g (h + r))).sum = (pads.map g).sum := by
  have hperm : (pads.map (fun r => r + h)).Perm pads := by
    rw [List.perm_ext_iff_of_nodup (nodup_of_pairwiseNeq _ (pairwiseNeq_map_add h pads hp))
      (nodup_of_pairwiseNeq _ hp)]
    intro a
    constructor
    · intro _; exact hall a
    · intro _
      exact List.mem_map.mpr ⟨a + -h, hall _, by
        rw [SimpleField.add_assoc, SimpleField.add_comm (-h) h, SimpleField.add_neg, SimpleField.add_comm,
          SimpleField.zero_add]⟩
  have hp2 := (hperm.map g).sum_nat
  rw [List.map_map] at hp2
  rw [← hp2]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_def, SimpleField.add_comm h r]


/-! ### The tags of adaptively chosen statements -/

/-- The tags seen when each statement is chosen from the tags before it (`next seen`), with key k and pads rs: the
tags so far, then one more for each pad. -/
def adaptiveTags (next : List F → List F) (k : F) : List F → List F → List F
  | seen, [] => seen
  | seen, r :: rs => adaptiveTags next k (seen ++ [hornerFold k 0 (next seen) + r]) rs

omit [DecidableEq F] in
theorem adaptiveTags_prefix (next : List F → List F) (k : F) (rs : List F) :
    ∀ seen : List F, ∃ more, adaptiveTags next k seen rs = seen ++ more := by
  induction rs with
  | nil => intro seen; exact ⟨[], by simp [adaptiveTags]⟩
  | cons r rs ih =>
    intro seen
    obtain ⟨more, hm⟩ := ih (seen ++ [hornerFold k 0 (next seen) + r])
    exact ⟨(hornerFold k 0 (next seen) + r) :: more, by simp [adaptiveTags, hm]⟩

/-- **The tags of adaptively chosen statements say nothing about the key.** Each statement chosen from the tags seen
before it, any way at all: for every key k and every list of n tags, exactly one list of n pads gives those tags. With
the pads uniform, every tag list is as likely under one key as under another: P(K = k | T = t) = P(K = k). -/
theorem adaptive_tags_hide_key (pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (next : List F → List F) (k : F) (n : Nat) :
    ∀ (seen tags : List F), tags.length = n →
      ((padLists pads n).filter (fun rs => decide (adaptiveTags next k seen rs = seen ++ tags))).length = 1 := by
  induction n with
  | zero =>
    intro seen tags htags
    rw [List.eq_nil_of_length_eq_zero htags]
    simp [padLists, adaptiveTags]
  | succ n ih =>
    intro seen tags htags
    match tags, htags with
    | t :: tags, htags =>
      have hlen : tags.length = n := by simpa using htags
      rw [padLists, count_flatMap]
      have hterm : ∀ r ∈ pads,
          ((padLists pads n).filter (fun rs => decide (adaptiveTags next k seen (r :: rs) = seen ++ t :: tags))).length
            = if decide (hornerFold k 0 (next seen) + r = t) then 1 else 0 := by
        intro r _
        by_cases hr : hornerFold k 0 (next seen) + r = t
        · simp only [hr, decide_true, ite_true, adaptiveTags]
          have := ih (seen ++ [t]) tags hlen
          simpa using this
        · simp only [hr, decide_false]
          simp only [adaptiveTags]
          rw [List.filter_eq_nil_iff.mpr]
          · rfl
          · intro rs _ heq
            obtain ⟨more, hm⟩ := adaptiveTags_prefix next k rs (seen ++ [hornerFold k 0 (next seen) + r])
            have h2 := of_decide_eq_true heq
            rw [hm] at h2
            simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq, List.cons.injEq] at h2
            exact hr h2.1
      rw [List.map_congr_left hterm, sum_map_ite, Nat.one_mul]
      exact pads_one pads hp hall _ t

/-! ### Honest tags and tries, interleaved -/

/-- What the forger does next: `.inl bs` asks for the honest statement bs and sees its tag; `.inr a` sends the try a
(seen blocks, forged blocks, change of tag). -/
abbrev Move (F : Type) := List F ⊕ (List F × List F × F)

/-- Whether some try is accepted in n steps, with key k and pads rs, the forger having seen `tags` and refusals
`ans` so far. An honest statement takes the next pad and adds its tag; a try is checked while fewer than Q have
failed, and once Q have the side is retired and the run ends. The run stops at the first accepted try. -/
def runAccepted (forger : List F → List Bool → Move F) (k : F) (Q : Nat) :
    Nat → List F → List Bool → List F → Bool
  | 0, _, _, _ => false
  | n + 1, tags, ans, rs =>
    match forger tags ans with
    | .inl bs => runAccepted forger k Q n (tags ++ [hornerFold k 0 bs + rs.headD 0]) ans rs.tail
    | .inr a => decide (ans.length < Q) &&
        (macFits a.1 a.2.1 a.2.2 k || runAccepted forger k Q n tags (ans ++ [false]) rs.tail)

/-- The joint space: every key with every list of n pads, each pair once. -/
def jointSpace (keys pads : List F) (n : Nat) : List (F × List F) :=
  keys.flatMap (fun k => (padLists pads n).map (fun rs => (k, rs)))

/-- The chance, (k, rs) uniform over the joint space, that some try is accepted within n steps. -/
def transcriptProbability (keys pads : List F) (forger : List F → List Bool → Move F) (Q n : Nat) : Rat :=
  (((jointSpace keys pads n).filter (fun x => runAccepted forger x.1 Q n [] [] x.2)).length : Rat)
    / ((jointSpace keys pads n).length : Rat)

/-- (a·m)/(d·a) = m/d. -/
theorem rat_mul_div_mul_cancel (a m d : Rat) (ha : a ≠ 0) (hd : d ≠ 0) : (a * m) / (d * a) = m / d := by
  grind

/-- A try that is a new forgery of at most Lmax blocks fits at most Lmax of the keys. -/
theorem try_fits_le (keys : List F) (hpw : PairwiseNeq keys) (a : List F × List F × F) (Lmax : Nat)
    (hd : (a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0)
    (hl : tryWeight a ≤ Lmax) :
    (keys.filter (macFits a.1 a.2.1 a.2.2)).length ≤ Lmax := by
  have hfits : ∀ k ∈ keys.filter (macFits a.1 a.2.1 a.2.2), hornerFold k 0 a.2.1 = hornerFold k 0 a.1 + a.2.2 := by
    intro k hk
    have h := (List.mem_filter.mp hk).2
    unfold macFits at h
    exact of_decide_eq_true h
  have := mac_offset_root_bound a.1 a.2.1 a.2.2 hd _ (pairwiseNeq_filter _ keys hpw) hfits
  unfold tryWeight at hl
  omega

/-- **The count.** With honest statements and tries interleaved as the forger likes, the pairs (k, rs) under which
some try is accepted number at most |pads|^n · (Q − failures so far) · Lmax. -/
theorem transcript_count (keys pads : List F) (hpw : PairwiseNeq keys) (hp : PairwiseNeq pads)
    (hall : ∀ x : F, x ∈ pads) (forger : List F → List Bool → Move F) (Q Lmax : Nat)
    (hmove : ∀ tags ans a, forger tags ans = .inr a →
      ((a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0)
        ∧ tryWeight a ≤ Lmax) (n : Nat) :
    ∀ (tags : List F) (ans : List Bool), ans.length ≤ Q →
      (keys.map (fun k => ((padLists pads n).filter (runAccepted forger k Q n tags ans)).length)).sum
        ≤ pads.length ^ n * ((Q - ans.length) * Lmax) := by
  induction n with
  | zero => intro tags ans _; simp [runAccepted, padLists, sum_map_const]
  | succ n ih =>
    intro tags ans hans
    cases hf : forger tags ans with
    | inl bs =>
      have hk : ∀ k ∈ keys, ((padLists pads (n + 1)).filter (runAccepted forger k Q (n + 1) tags ans)).length
          = (pads.map (fun t => ((padLists pads n).filter (runAccepted forger k Q n (tags ++ [t]) ans)).length)).sum := by
        intro k _
        rw [padLists, count_flatMap]
        simp only [runAccepted, hf, List.headD_cons, List.tail_cons]
        exact sum_shift pads hp hall (hornerFold k 0 bs)
          (fun t => ((padLists pads n).filter (runAccepted forger k Q n (tags ++ [t]) ans)).length)
      rw [List.map_congr_left hk, sum_comm]
      have hle := sum_map_le pads _ (pads.length ^ n * ((Q - ans.length) * Lmax)) (fun t _ => ih (tags ++ [t]) ans hans)
      rw [Nat.pow_succ, Nat.mul_comm (pads.length ^ n) pads.length, Nat.mul_assoc]
      exact hle
    | inr a =>
      obtain ⟨hd, hl⟩ := hmove tags ans a hf
      by_cases hq : ans.length < Q
      · -- one key's count: the run's pads after the first don't depend on it
        have hk : ∀ k ∈ keys, ((padLists pads (n + 1)).filter (runAccepted forger k Q (n + 1) tags ans)).length
            ≤ pads.length * ((if macFits a.1 a.2.1 a.2.2 k then pads.length ^ n else 0)
                + ((padLists pads n).filter (runAccepted forger k Q n tags (ans ++ [false]))).length) := by
          intro k _
          rw [padLists, count_flatMap]
          simp only [runAccepted, hf, List.tail_cons, hq, decide_true, Bool.true_and]
          rw [sum_map_const]
          apply Nat.mul_le_mul_left
          cases hfit : macFits a.1 a.2.1 a.2.2 k
          · simp
          · simp only [Bool.true_or, ite_true]
            have hall' : (padLists pads n).filter (fun _ => true) = padLists pads n :=
              List.filter_eq_self.mpr (fun _ _ => rfl)
            rw [hall', padLists_length]
            exact Nat.le_add_right _ _
        have hsum := sum_map_mono keys _ _ hk
        rw [sum_map_mul_left, sum_map_add, sum_map_ite] at hsum
        have hfits := try_fits_le keys hpw a Lmax hd hl
        have hrest := ih tags (ans ++ [false]) (by simp; omega)
        simp only [List.length_append, List.length_cons, List.length_nil] at hrest
        have hQ : Q - ans.length = (Q - (ans.length + 0 + 1)) + 1 := by omega
        simp only [Nat.add_zero, Nat.zero_add] at hrest hQ
        rw [hQ, Nat.succ_mul, Nat.mul_add, Nat.pow_succ]
        have h1 : pads.length ^ n * (keys.filter (macFits a.1 a.2.1 a.2.2)).length ≤ pads.length ^ n * Lmax :=
          Nat.mul_le_mul_left _ hfits
        have h2 := Nat.add_le_add h1 hrest
        have h3 := Nat.mul_le_mul_left pads.length h2
        apply Nat.le_trans hsum
        apply Nat.le_trans h3
        rw [Nat.mul_add]
        apply Nat.le_of_eq
        ac_rfl
      · have hk : ∀ k ∈ keys, ((padLists pads (n + 1)).filter (runAccepted forger k Q (n + 1) tags ans)).length = 0 := by
          intro k _
          simp [runAccepted, hf, hq]
        rw [List.map_congr_left hk, sum_map_const]
        simp

/-- **A side's whole life, with honest tags.** The forger asks for honest statements of its choosing, sees their
tags, and sends tries, interleaved and adapted as it likes; every try is a new forgery of at most Lmax blocks, and
the book retires the side after Q ≤ 2^16 failures. With (k, rs) uniform over 2^128 keys and n pads drawn on their own
from all of F, some try is accepted with probability at most 2^16·Lmax / 2^128, however many honest statements it
sees: the same bound as with none. -/
theorem mac_transcript_side_life (keys pads : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (forger : List F → List Bool → Move F) (Q Lmax n : Nat)
    (hQ : Q ≤ 2 ^ 16)
    (hmove : ∀ tags ans a, forger tags ans = .inr a →
      ((a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0)
        ∧ tryWeight a ≤ Lmax) :
    transcriptProbability keys pads forger Q n ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  unfold transcriptProbability jointSpace
  rw [count_flatMap, List.length_flatMap]
  simp only [List.length_map, padLists_length, sum_map_const]
  have hc := transcript_count keys pads hpw hp hall forger Q Lmax hmove n [] [] (Nat.zero_le _)
  simp only [List.length_nil, Nat.sub_zero] at hc
  have hpads : 0 < pads.length := List.length_pos_of_mem (hall 0)
  have hA : 0 < pads.length ^ n := Nat.pow_pos hpads
  rw [hsize]
  -- count ≤ A·Q·Lmax ≤ A·2^16·Lmax, and the space has 2^128·A pairs
  have hc' : (keys.map (fun k => ((padLists pads n).filter (fun rs => runAccepted forger k Q n [] [] rs)).length)).sum
      ≤ pads.length ^ n * (2 ^ 16 * Lmax) :=
    Nat.le_trans hc (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQ))
  have hden : (0 : Rat) < ((2 ^ 128 * pads.length ^ n : Nat) : Rat) := by
    exact_mod_cast Nat.mul_pos (Nat.two_pow_pos 128) hA
  have hcast : (((keys.map (fun k => ((padLists pads n).filter (fun rs => runAccepted forger k Q n [] [] rs)).length)).sum
      : Nat) : Rat) ≤ (((pads.length ^ n) : Nat) : Rat) * ((2 ^ 16 * Lmax : Nat) : Rat) := by exact_mod_cast hc'
  have hstep := rat_div_le_div _ _ _ hden hcast
  apply Rat.le_trans hstep
  have hAq : ((pads.length ^ n : Nat) : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hA)
  have hDq : ((2 ^ 128 : Nat) : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos 128))
  push_cast
  push_cast at hAq hDq
  rw [rat_mul_div_mul_cancel _ _ _ hAq hDq]
  exact Rat.le_refl

end
end Irl
