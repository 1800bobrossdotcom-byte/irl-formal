module

/-
From root counts to probabilities (docs/formal.md section 20; claims ledger C2, C4).

Sections 17's theorems count keys: a forgery fits at most max(L, L') keys, a tampered share passes for at most d + 1
values of x. F6.3 and F6.5 are statements about probability, and until now the step from the count to the
probability — divide by 2^128 — was bookkeeping outside Lean. Here it is a theorem. The key space is any
duplicate-free list `keys` (for Tetelestai, the 2^128 elements of GF(2^128)); drawing the key uniformly from it, the
probability that a forgery is right is the fraction of `keys` that fit, and that fraction is at most the root bound
over the list's length. What stays outside Lean is the uniformity itself: that k, r and x really are drawn uniformly is
the key book's randomness (docs/tetelestai.md), not mathematics.

  mac_forgery_probability : (keys that fit) / (all keys) ≤ max(L, L') / (all keys)
  amd_tamper_probability  : (x that pass)   / (all x)    ≤ (d + 1)    / (all x)

With `keys.length = 2^128` the right-hand sides are F6.3's max(L, L')/2^128 and F6.5's (d + 1)/2^128 exactly
(`mac_forgery_probability_gf128`, `amd_tamper_probability_gf128`).
-/
public import Irl.Mac

namespace Irl

@[expose] public section

variable {F : Type} [SimpleField F] [DecidableEq F]

/-- A list's duplicate-free sublist is duplicate-free. -/
theorem pairwiseNeq_filter (p : F → Bool) : ∀ (l : List F), PairwiseNeq l → PairwiseNeq (l.filter p) := by
  intro l
  induction l with
  | nil => intro _; exact trivial
  | cons a rest ih =>
    intro h
    obtain ⟨ha, hrest⟩ := h
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp]
      refine ⟨?_, ih hrest⟩
      intro b hb
      exact ha b (List.mem_filter.mp hb).1
    · rw [List.filter_cons_of_neg hp]
      exact ih hrest

/-- c ≤ m and n > 0 give c/n ≤ m/n (the only division fact the probabilities need, proved from Rat.mul_pos). -/
theorem rat_div_le_div (c m n : Rat) (hn : 0 < n) (h : c ≤ m) : c / n ≤ m / n := by
  apply Classical.byContradiction
  intro hnot
  have hgap : 0 < c / n - m / n := by grind
  have hprod : 0 < (c / n - m / n) * n := Rat.mul_pos hgap hn
  have hid : (c / n - m / n) * n = c - m := by grind
  grind

/-! ### The one-time MAC (F6.3) -/

/-- Whether the key k makes the forgery (blocks bs', tag moved by Δ) right for a message with blocks bs. -/
def macFits (bs bs' : List F) (Δ : F) (k : F) : Bool :=
  decide (hornerFold k 0 bs' = hornerFold k 0 bs + Δ)

/-- The forgery's chance with the key drawn uniformly from `keys`: the fraction of keys that fit. -/
def macForgeryProbability (keys : List F) (bs bs' : List F) (Δ : F) : Rat :=
  ((keys.filter (macFits bs bs' Δ)).length : Rat) / (keys.length : Rat)

/-- **F6.3 as a probability.** Over any duplicate-free key space, a forgery that isn't the message itself with its own
tag is right with probability at most max(L, L') / |keys|. -/
theorem mac_forgery_probability
    (keys : List F) (hpw : PairwiseNeq keys) (hn : 0 < keys.length)
    (bs bs' : List F) (Δ : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ Δ ≠ 0) :
    macForgeryProbability keys bs bs' Δ ≤ ((max bs.length bs'.length : Nat) : Rat) / (keys.length : Rat) := by
  unfold macForgeryProbability
  have hfits : ∀ k ∈ keys.filter (macFits bs bs' Δ), hornerFold k 0 bs' = hornerFold k 0 bs + Δ := by
    intro k hk
    have h := (List.mem_filter.mp hk).2
    unfold macFits at h
    exact of_decide_eq_true h
  have hcount : (keys.filter (macFits bs bs' Δ)).length ≤ max bs.length bs'.length :=
    mac_offset_root_bound bs bs' Δ hdiff _ (pairwiseNeq_filter _ keys hpw) hfits
  have hcast : ((keys.filter (macFits bs bs' Δ)).length : Rat) ≤ ((max bs.length bs'.length : Nat) : Rat) := by
    exact_mod_cast hcount
  have hpos : (0 : Rat) < (keys.length : Rat) := by exact_mod_cast hn
  exact rat_div_le_div _ _ _ hpos hcast

/-- With GF(2^128)'s 2^128 keys: max(L, L') / 2^128. -/
theorem mac_forgery_probability_gf128
    (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (bs bs' : List F) (Δ : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ Δ ≠ 0) :
    macForgeryProbability keys bs bs' Δ ≤ ((max bs.length bs'.length : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  have h := mac_forgery_probability keys hpw (by rw [hsize]; decide) bs bs' Δ hdiff
  rw [hsize] at h
  exact h

/-! ### The recovery shares (F6.5) -/

/-- Whether the value x lets a tampered share (s', the x part moved by a, the tag by c) pass the check. -/
def amdPasses (s s' : List F) (a c : F) (x : F) : Bool :=
  decide (amdTag s' (x + a) = amdTag s x + c)

/-- The tampering's chance with x drawn uniformly from `xs`. -/
def amdTamperProbability (xs : List F) (s s' : List F) (a c : F) : Rat :=
  ((xs.filter (amdPasses s s' a c)).length : Rat) / (xs.length : Rat)

/-- **F6.5 as a probability.** In characteristic 2 with d odd, any change but none passes with probability at most
(d + 1) / |xs| over a duplicate-free space of x. -/
theorem amd_tamper_probability
    (char2 : ∀ b : F, b + b = 0)
    (d : Nat) (hodd : d % 2 = 1)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (a c : F) (hoff : ¬(s' = s ∧ a = 0 ∧ c = 0))
    (xs : List F) (hpw : PairwiseNeq xs) (hn : 0 < xs.length) :
    amdTamperProbability xs s s' a c ≤ ((d + 1 : Nat) : Rat) / (xs.length : Rat) := by
  unfold amdTamperProbability
  have hpass : ∀ x ∈ xs.filter (amdPasses s s' a c), amdTag s' (x + a) = amdTag s x + c := by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    unfold amdPasses at h
    exact of_decide_eq_true h
  have hcount : (xs.filter (amdPasses s s' a c)).length ≤ d + 1 :=
    amd_offset_root_bound char2 d hodd s s' hs hs' a c hoff _ (pairwiseNeq_filter _ xs hpw) hpass
  have hcast : ((xs.filter (amdPasses s s' a c)).length : Rat) ≤ ((d + 1 : Nat) : Rat) := by
    exact_mod_cast hcount
  have hpos : (0 : Rat) < (xs.length : Rat) := by exact_mod_cast hn
  exact rat_div_le_div _ _ _ hpos hcast

/-- With GF(2^128)'s 2^128 values of x: (d + 1) / 2^128. -/
theorem amd_tamper_probability_gf128
    (char2 : ∀ b : F, b + b = 0)
    (d : Nat) (hodd : d % 2 = 1)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (a c : F) (hoff : ¬(s' = s ∧ a = 0 ∧ c = 0))
    (xs : List F) (hpw : PairwiseNeq xs) (hsize : xs.length = 2 ^ 128) :
    amdTamperProbability xs s s' a c ≤ ((d + 1 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  have h := amd_tamper_probability char2 d hodd s s' hs hs' a c hoff xs hpw (by rw [hsize]; decide)
  rw [hsize] at h
  exact h

/-- GF(2) is the smallest case: its two keys, and a forgery that moves the tag, fit on at most one of them. -/
example : macForgeryProbability [false, true] [true] [true] true ≤ (1 : Rat) / 2 := by
  have hpw : PairwiseNeq [false, true] := by simp [PairwiseNeq]
  have h := mac_forgery_probability [false, true] hpw (by decide) [true] [true] true (Or.inr (Or.inr (by decide)))
  simpa using h

end
end Irl
