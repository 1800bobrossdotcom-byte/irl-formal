module

/-
The one-time MAC with its pad, end to end (docs/formal.md section 22; claims ledger C25).

Irl/Mac.lean bounds the keys a forged tag can fit when the forger may move the tag by any offset Δ; Irl/Pad.lean says
why that is the right question: the pad hides the hash. Here the two are joined into the statement F6.3 actually
makes about mac.js. The secret is a state (k, r), a hash key with a pad, drawn from `keys × pads`; the forger sees
one message and its tag t = H_k(bs) + r, and sends another message with a tag t'. Counting states:

  mac_tag_hides_key : the states consistent with what the forger saw number exactly |keys| — every key, by one pad each,
                      so the tag seen says nothing about k;
  mac_pad_security  : among those states, the fraction that also make the forgery pass is at most max(L, L')/|keys|,
                      and with 2^128 keys that is max(L, L')/2^128 (mac_pad_security_gf128).

The second is `mac_forgery_probability` with Δ = t' − t: the forger's chance, conditioned on the view, is the
offset bound exactly (macPadConditional_eq). What stays outside Lean is that (k, r) is drawn uniformly and used once
(the key book; ledger C18), which is what makes "fraction of states consistent with the view" the forger's probability.
-/
public import Irl.Probability
public import Irl.Pad

namespace Irl

@[expose] public section

variable {F : Type} [SimpleField F]

/-! ### The algebra of one pad -/

theorem pad_shift (h t t' : F) : (h + (t' + -t)) + (t + -h) = t' := by
  rw [SimpleField.add_comm t (-h), sf_add_mid, SimpleField.add_neg, SimpleField.zero_add, SimpleField.add_assoc,
    SimpleField.add_comm (-t) t, SimpleField.add_neg, sf_add_zero]

theorem pad_shift_inv (h h' t t' : F) (e : h' + (t + -h) = t') : h' = h + (t' + -t) := by
  have e2 : (t + -h) + h' = (t + -h) + (h + (t' + -t)) := by
    rw [SimpleField.add_comm (t + -h) h', e, SimpleField.add_comm (t + -h), pad_shift]
  exact sf_add_left_cancel _ _ _ e2

theorem nodup_of_pairwiseNeq {α : Type} : ∀ (l : List α), PairwiseNeq l → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro h
    obtain ⟨ha, hrest⟩ := h
    exact List.nodup_cons.mpr ⟨fun hmem => ha a hmem rfl, ih hrest⟩

variable [DecidableEq F]

/-- The secret states: every hash key with every pad. -/
def states (keys pads : List F) : List (F × F) := keys.flatMap (fun k => pads.map (fun r => (k, r)))

/-- Whether the state (k, r) gives the blocks bs the tag t: mac.js's tagOf is hornerFold plus the pad. -/
def macView (bs : List F) (t : F) (s : F × F) : Bool := decide (hornerFold s.1 0 bs + s.2 = t)

/-- The forger's chance: among the states consistent with the (message, tag) seen, the fraction that also give the
forged message its forged tag. -/
def macPadConditional (keys pads : List F) (bs : List F) (t : F) (bs' : List F) (t' : F) : Rat :=
  (((states keys pads).filter (fun s => macView bs t s && macView bs' t' s)).length : Rat)
    / (((states keys pads).filter (macView bs t)).length : Rat)

/-- Over a complete, duplicate-free list of pads, exactly one gives the hash h the tag t. -/
theorem pads_one (pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (h t : F) :
    (pads.filter (fun r => decide (h + r = t))).length = 1 := by
  apply filter_length_one _ _ (nodup_of_pairwiseNeq pads hp) (t + -h) (hall _)
  · exact decide_eq_true (pad_exists h t)
  · intro y _ hy
    exact pad_unique h t y (of_decide_eq_true hy)

/-! ### Counting states, one key at a time -/

theorem states_cons (k : F) (ks pads : List F) :
    states (k :: ks) pads = pads.map (fun r => (k, r)) ++ states ks pads := by
  show List.flatMap (fun k => pads.map (fun r => (k, r))) (k :: ks) = _
  rw [List.flatMap_cons]
  rfl

theorem view_inner (k : F) (pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (bs : List F) (t : F) :
    ((pads.map (fun r => (k, r))).filter (macView bs t)).length = 1 := by
  rw [List.filter_map, List.length_map]
  exact pads_one pads hp hall (hornerFold k 0 bs) t

theorem both_inner (k : F) (pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs bs' : List F) (t t' : F) :
    ((pads.map (fun r => (k, r))).filter (fun s => macView bs t s && macView bs' t' s)).length
      = if macFits bs bs' (t' + -t) k = true then 1 else 0 := by
  rw [List.filter_map, List.length_map]
  show (pads.filter (fun r => decide (hornerFold k 0 bs + r = t) && decide (hornerFold k 0 bs' + r = t'))).length = _
  by_cases hf : macFits bs bs' (t' + -t) k = true
  · rw [ite_eq_left hf]
    have hfit : hornerFold k 0 bs' = hornerFold k 0 bs + (t' + -t) := of_decide_eq_true hf
    apply filter_length_one _ _ (nodup_of_pairwiseNeq pads hp) (t + -(hornerFold k 0 bs)) (hall _)
    · apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true (pad_exists _ _), decide_eq_true ?_⟩
      rw [hfit]
      exact pad_shift _ _ _
    · intro y _ hy
      exact pad_unique _ _ y (of_decide_eq_true (Bool.and_eq_true_iff.mp hy).1)
  · rw [ite_eq_right hf]
    have hnil : pads.filter (fun r => decide (hornerFold k 0 bs + r = t) && decide (hornerFold k 0 bs' + r = t')) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r _ hr
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hr
      have hr' : r = t + -(hornerFold k 0 bs) := pad_unique _ _ r (of_decide_eq_true h1)
      have e : hornerFold k 0 bs' + (t + -(hornerFold k 0 bs)) = t' := by rw [← hr']; exact of_decide_eq_true h2
      exact hf (decide_eq_true (pad_shift_inv _ _ _ _ e))
    rw [hnil]
    rfl

theorem view_count (pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (bs : List F) (t : F) :
    ∀ (keys : List F), ((states keys pads).filter (macView bs t)).length = keys.length := by
  intro keys
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    rw [states_cons, List.filter_append, List.length_append, view_inner k pads hp hall bs t, ih, List.length_cons]
    omega

theorem both_count (pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (bs bs' : List F) (t t' : F) :
    ∀ (keys : List F), ((states keys pads).filter (fun s => macView bs t s && macView bs' t' s)).length
      = (keys.filter (macFits bs bs' (t' + -t))).length := by
  intro keys
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    rw [states_cons, List.filter_append, List.length_append, both_inner k pads hp hall bs bs' t t', ih, List.filter_cons]
    by_cases hf : macFits bs bs' (t' + -t) k = true
    · rw [ite_eq_left hf, ite_eq_left hf, List.length_cons]; omega
    · rw [ite_eq_right hf, ite_eq_right hf]; omega

/-! ### The theorems -/

/-- **The tag hides the key.** Whatever the keys, the states consistent with the (message, tag) seen are exactly one per
key: the tag rules out no key, and says nothing about k. -/
theorem mac_tag_hides_key (keys pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs : List F) (t : F) :
    ((states keys pads).filter (macView bs t)).length = keys.length :=
  view_count pads hp hall bs t keys

/-- The forger's chance, conditioned on the view, is the offset bound's fraction with Δ = t' − t. -/
theorem macPadConditional_eq (keys pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs bs' : List F) (t t' : F) :
    macPadConditional keys pads bs t bs' t' = macForgeryProbability keys bs bs' (t' + -t) := by
  unfold macPadConditional macForgeryProbability
  rw [both_count pads hp hall bs bs' t t' keys, view_count pads hp hall bs t keys]

/-- **F6.3, end to end.** The secret state (k, r) drawn from `keys × pads`, the forger shown one (message, tag) and
sending another message, or the same message with another tag: among the states consistent with what was seen, the
fraction that make the forgery pass is at most max(L, L') / |keys|. -/
theorem mac_pad_security (keys pads : List F) (hk : PairwiseNeq keys) (hn : 0 < keys.length)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs bs' : List F) (t t' : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ t' ≠ t) :
    macPadConditional keys pads bs t bs' t' ≤ ((max bs.length bs'.length : Nat) : Rat) / (keys.length : Rat) := by
  rw [macPadConditional_eq keys pads hp hall]
  apply mac_forgery_probability keys hk hn bs bs' (t' + -t)
  rcases hdiff with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right
    intro hz
    exact h (sf_eq_of_add_neg t' t hz)

/-- With GF(2^128)'s 2^128 keys: max(L, L') / 2^128. -/
theorem mac_pad_security_gf128 (keys pads : List F) (hk : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs bs' : List F) (t t' : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ t' ≠ t) :
    macPadConditional keys pads bs t bs' t' ≤ ((max bs.length bs'.length : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  have h := mac_pad_security keys pads hk (by rw [hsize]; decide) hp hall bs bs' t t' hdiff
  rw [hsize] at h
  exact h

/-- GF(2): two keys, two pads, four states; the tag seen is consistent with both keys, and a forgery that moves the
tag passes in at most half of them. -/
example : ((states [false, true] [false, true]).filter (macView [true] true)).length = 2 := by
  have hp : PairwiseNeq [false, true] := by simp [PairwiseNeq]
  exact mac_tag_hides_key [false, true] [false, true] hp (by decide) [true] true
example : macPadConditional [false, true] [false, true] [true] true [true] false ≤ (1 : Rat) / 2 := by
  have hp : PairwiseNeq [false, true] := by simp [PairwiseNeq]
  have h := mac_pad_security [false, true] [false, true] hp (by decide) hp (by decide) [true] [true] true false
    (Or.inr (Or.inr (by decide)))
  simpa using h

end
end Irl
