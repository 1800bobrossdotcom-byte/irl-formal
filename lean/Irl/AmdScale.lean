module

/-
The scaled-forgery theorem for Tetelestai's version 2 recovery sheets (src/tetelestai/shares.js, docs/tetelestai.md,
docs/open-problems.md IRL-015), in Lean with no Mathlib.

A recovery sheet says which point its share is at, and nothing ties the two together. In version 1 (TTL1) the shares
are Shamir's over GF(2^8), byte by byte, while the AMD code is over GF(2^128): a sheet whose point was changed
multiplies every byte of the encoding by one GF(2^8) scalar, which is not a multiplication in GF(2^128), and the AMD
offset theorem (Irl/Amd.lean) doesn't cover it. In version 2 (TTL2) the shares are Shamir's over GF(2^128) itself, so
whatever sheets someone holding fewer than k makes up, what is put back is

  g·(s, x, t) + (Δs, a, c)        one scalar g in the field, an offset that doesn't depend on x,

(g = 1 is a changed value, the offset theorem's case; g = 0 is a group whose every value the forger already holds).
This file proves the remaining case, over any field of characteristic 2:

  amd_scale_root_bound : when d + 1 is a power of 2 and g is neither 0 nor 1, every list of distinct x with
                         amdTag s' (g·x + a) = g·amdTag s x + c has length at most d + 2, whatever s, s', a, c are.

The failure is one polynomial in x of degree d + 2 whose top coefficient is g^(d+2) − g = g·(g^(d+1) − 1). That is
nonzero exactly when g^(d+1) ≠ 1, and with d + 1 = 2^j, g^(2^j) = 1 means (g + 1)^(2^j) = 0 in characteristic 2
(squaring is additive there), so g = 1. This is why shares.js's version 2 takes d from 1, 3, 7, 15, 31: with d = 5,
d + 1 = 6, a cube root of unity g (one exists in GF(2^128), whose size less one, 2^128 − 1, is divisible by 3) makes
the top coefficient vanish.

SPDX-License-Identifier: Apache-2.0
-/
public import Irl.Amd
public import Irl.Probability
public import Irl.BenOr

namespace Irl

@[expose] public section

variable {F : Type} [SimpleField F]

/-! ### Powers -/

theorem powF_add (x : F) : ∀ (m n : Nat), powF x (m + n) = powF x m * powF x n := by
  intro m
  induction m with
  | zero => intro n; rw [Nat.zero_add]; exact (SimpleField.one_mul _).symm
  | succ m ih =>
    intro n
    rw [show m + 1 + n = (m + n) + 1 by omega]
    show x * powF x (m + n) = (x * powF x m) * powF x n
    rw [ih n, SimpleField.mul_assoc]

theorem powF_one_base : ∀ n : Nat, powF (1 : F) n = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => show (1 : F) * powF 1 n = 1; rw [ih, SimpleField.one_mul]

theorem powF_one (x : F) : powF x 1 = x := by
  show x * 1 = x
  exact sf_mul_one x

/-- In a field, x^n = 0 only for x = 0. -/
theorem eq_zero_of_powF_eq_zero (x : F) : ∀ n : Nat, powF x n = 0 → x = 0 := by
  intro n
  induction n with
  | zero => intro h; exact absurd h.symm SimpleField.zero_ne_one
  | succ n ih =>
    intro h
    rcases sf_integral x (powF x n) h with hx | hp
    · exact hx
    · exact ih hp

/-! ### Squaring is additive in characteristic 2 -/

theorem frobenius_sq (char2 : ∀ b : F, b + b = 0) (x y : F) : (x + y) * (x + y) = x * x + y * y := by
  rw [SimpleField.left_distrib, sf_right_distrib, sf_right_distrib, SimpleField.mul_comm y x]
  rw [SimpleField.add_assoc, ← SimpleField.add_assoc (x * y) (x * y) (y * y), char2 (x * y),
      SimpleField.zero_add]

theorem frobenius_pow2 (char2 : ∀ b : F, b + b = 0) (x y : F) :
    ∀ j : Nat, powF (x + y) (2 ^ j) = powF x (2 ^ j) + powF y (2 ^ j) := by
  intro j
  induction j with
  | zero => rw [Nat.pow_zero, powF_one, powF_one, powF_one]
  | succ j ih =>
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [Nat.pow_succ]; omega, powF_add, powF_add, powF_add, ih]
    exact frobenius_sq char2 _ _

/-- With d + 1 a power of 2, g^(d+2) = g only for g = 0 or g = 1. -/
theorem powF_succ_pow2_ne (char2 : ∀ b : F, b + b = 0) (g : F) (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (d j : Nat) (hpow : d + 1 = 2 ^ j) : powF g (d + 2) ≠ g := by
  intro h
  -- g · g^(d+1) = g · 1, and g ≠ 0 cancels: g^(2^j) = 1.
  have hmul : g * powF g (d + 1) = g * 1 := by
    rw [sf_mul_one]
    exact h
  have hcancel : powF g (d + 1) = 1 := by
    have h1 : SimpleField.inv g * (g * powF g (d + 1)) = SimpleField.inv g * (g * 1) := by rw [hmul]
    rw [← SimpleField.mul_assoc, ← SimpleField.mul_assoc, SimpleField.mul_comm (SimpleField.inv g) g,
        SimpleField.mul_inv_cancel g hg0, SimpleField.one_mul, SimpleField.one_mul] at h1
    exact h1
  rw [hpow] at hcancel
  -- (g + 1)^(2^j) = g^(2^j) + 1 = 1 + 1 = 0, so g + 1 = 0, so g = 1.
  have hsum : powF (g + 1) (2 ^ j) = 0 := by
    rw [frobenius_pow2 char2 g 1 j, hcancel, powF_one_base, char2 1]
  have hz : g + 1 = 0 := eq_zero_of_powF_eq_zero (g + 1) (2 ^ j) hsum
  apply hg1
  calc g = g + 0 := (sf_add_zero g).symm
    _ = g + (1 + 1) := by rw [char2 1]
    _ = (g + 1) + 1 := (SimpleField.add_assoc g 1 1).symm
    _ = 0 + 1 := by rw [hz]
    _ = 1 := SimpleField.zero_add 1

/-! ### Substituting g·x for x -/

/-- p(g·x), coefficient by coefficient: c_i becomes g^i · c_i. -/
def compScale (g : F) : List F → List F
  | [] => []
  | c :: p => c :: polyScale g (compScale g p)

theorem compScale_length (g : F) : ∀ p : List F, (compScale g p).length = p.length := by
  intro p
  induction p with
  | nil => rfl
  | cons c p ih =>
    show (polyScale g (compScale g p)).length + 1 = p.length + 1
    rw [polyScale_length, ih]

theorem compScale_eval (g : F) : ∀ (p : List F) (x : F), evalPoly (compScale g p) x = evalPoly p (g * x) := by
  intro p
  induction p with
  | nil => intro x; rfl
  | cons c p ih =>
    intro x
    show c + x * evalPoly (polyScale g (compScale g p)) x = c + (g * x) * evalPoly p (g * x)
    rw [polyScale_eval, ih x, ← SimpleField.mul_assoc, SimpleField.mul_comm x g]

theorem compScale_coeff (g : F) : ∀ (p : List F) (i : Nat), coeff (compScale g p) i = powF g i * coeff p i := by
  intro p
  induction p with
  | nil => intro i; show (0 : F) = powF g i * 0; exact (sf_mul_zero _).symm
  | cons c p ih =>
    intro i
    cases i with
    | zero => show c = 1 * c; exact (SimpleField.one_mul c).symm
    | succ i =>
      show coeff (polyScale g (compScale g p)) i = (g * powF g i) * coeff p i
      rw [polyScale_coeff, ih i, SimpleField.mul_assoc]

/-! ### The scaled forgery's polynomial and the theorem -/

/-- The check's failure under a scaled forgery, as one polynomial in x: amdTag s' (g·x + a) − (g·amdTag s x + c). -/
def scalePoly (s s' : List F) (g a c : F) : List F :=
  polySub (compScale g (compShift a (tagPoly s'))) (addConst c (polyScale g (tagPoly s)))

theorem scalePoly_length (s s' : List F) (g a c : F) (h : s'.length = s.length) :
    (scalePoly s s' g a c).length = s.length + 3 := by
  have hne : polyScale g (tagPoly s) ≠ [] := by simp [polyScale, tagPoly]
  rw [scalePoly, polySub_length, compScale_length, compShift_length, tagPoly_length, h]
  rw [compScale_length, compShift_length, tagPoly_length, addConst_length c _ hne, polyScale_length,
      tagPoly_length, h]

theorem scalePoly_coeff (s s' : List F) (g a c : F) (i : Nat) :
    coeff (scalePoly s s' g a c) i
      = coeff (compScale g (compShift a (tagPoly s'))) i + -(coeff (addConst c (polyScale g (tagPoly s))) i) :=
  polySub_coeff ..

/-- An x where the forged encoding passes is a root. -/
theorem scalePoly_eval_zero (s s' : List F) (g a c : F) (x : F)
    (h : amdTag s' (g * x + a) = g * amdTag s x + c) :
    evalPoly (scalePoly s s' g a c) x = 0 := by
  rw [scalePoly, polySub_eval, compScale_eval, compShift_eval, addConst_eval, polyScale_eval]
  show amdTag s' (g * x + a) + -(c + g * amdTag s x) = 0
  rw [h, SimpleField.add_comm (g * amdTag s x) c, SimpleField.add_neg]

/--
**The scaled-forgery theorem.** In characteristic 2, with d + 1 a power of 2, a forgery that scales the encoding by
g ∉ {0, 1} and shifts it by any (s', a, c) passes the recovery check for at most d + 2 values of x. With x uniform
over GF(2^128): probability at most (d + 2)/2^128, whatever the forger knows, the secret included.
-/
theorem amd_scale_root_bound
    (char2 : ∀ b : F, b + b = 0)
    (d j : Nat) (hpow : d + 1 = 2 ^ j)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (g a c : F) (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (xs : List F) (hpw : PairwiseNeq xs)
    (hpass : ∀ x ∈ xs, amdTag s' (g * x + a) = g * amdTag s x + c) :
    xs.length ≤ d + 2 := by
  have hlen : (scalePoly s s' g a c).length = d + 3 := by
    rw [scalePoly_length s s' g a c (by omega)]; omega
  -- The top coefficient is g^(d+2)·1 − g·1, which isn't 0.
  have htop : coeff (scalePoly s s' g a c) (d + 2) ≠ 0 := by
    rw [scalePoly_coeff, compScale_coeff,
        compShift_coeff_top a (tagPoly s') (d + 2) (by rw [tagPoly_length]; omega),
        addConst_coeff_succ, polyScale_coeff]
    have h1 : coeff (tagPoly s') (d + 2) = 1 := by
      have := tagPoly_coeff_d2 s'; rw [hs'] at this; exact this
    have h2 : coeff (tagPoly s) (d + 2) = 1 := by
      have := tagPoly_coeff_d2 s; rw [hs] at this; exact this
    rw [h1, h2, sf_mul_one, sf_mul_one]
    intro h0
    exact powF_succ_pow2_ne char2 g hg0 hg1 d j hpow (sf_eq_of_add_neg _ _ h0)
  exact poly_root_bound (d + 2) (scalePoly s s' g a c) xs (by omega) (polyNonzero_of_coeff _ _ htop) hpw
    (fun x hx => scalePoly_eval_zero s s' g a c x (hpass x hx))

/-! ### As a probability, and over GF(2^128) -/

/-- Whether a scaled forgery passes at x. -/
def amdScalePasses [DecidableEq F] (s s' : List F) (g a c : F) (x : F) : Bool :=
  decide (amdTag s' (g * x + a) = g * amdTag s x + c)

/-- The scaled forgery's chance with x drawn uniformly from `xs`. -/
def amdScaleProbability [DecidableEq F] (xs : List F) (s s' : List F) (g a c : F) : Rat :=
  ((xs.filter (amdScalePasses s s' g a c)).length : Rat) / (xs.length : Rat)

theorem amd_scale_probability [DecidableEq F]
    (char2 : ∀ b : F, b + b = 0)
    (d j : Nat) (hpow : d + 1 = 2 ^ j)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (g a c : F) (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (xs : List F) (hpw : PairwiseNeq xs) (hn : 0 < xs.length) :
    amdScaleProbability xs s s' g a c ≤ ((d + 2 : Nat) : Rat) / (xs.length : Rat) := by
  unfold amdScaleProbability
  have hpass : ∀ x ∈ xs.filter (amdScalePasses s s' g a c), amdTag s' (g * x + a) = g * amdTag s x + c := by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    unfold amdScalePasses at h
    exact of_decide_eq_true h
  have hcount : (xs.filter (amdScalePasses s s' g a c)).length ≤ d + 2 :=
    amd_scale_root_bound char2 d j hpow s s' hs hs' g a c hg0 hg1 _ (pairwiseNeq_filter _ xs hpw) hpass
  have hcast : ((xs.filter (amdScalePasses s s' g a c)).length : Rat) ≤ ((d + 2 : Nat) : Rat) := by
    exact_mod_cast hcount
  have hpos : (0 : Rat) < (xs.length : Rat) := by exact_mod_cast hn
  exact rat_div_le_div _ _ _ hpos hcast

/-- With GF(2^128)'s 2^128 values of x: (d + 2) / 2^128. -/
theorem amd_scale_probability_gf128 [DecidableEq F]
    (char2 : ∀ b : F, b + b = 0)
    (d j : Nat) (hpow : d + 1 = 2 ^ j)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (g a c : F) (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (xs : List F) (hpw : PairwiseNeq xs) (hsize : xs.length = 2 ^ 128) :
    amdScaleProbability xs s s' g a c ≤ ((d + 2 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  have h := amd_scale_probability char2 d j hpow s s' hs hs' g a c hg0 hg1 xs hpw (by rw [hsize]; decide)
  rw [hsize] at h
  exact h

/- As in Irl/GF128.lean: checking `PairwiseNeq allGF128` must not unfold the predicate over a 2^128-element list. -/
attribute [local irreducible] PairwiseNeq

/-- IRL-015 over GF(2^128) as the code computes it, given that GCM's polynomial is irreducible. -/
theorem amd_scale_security_field [GcmIrreducible] (d j : Nat) (hpow : d + 1 = 2 ^ j) (s s' : List GF128)
    (hs : s.length = d) (hs' : s'.length = d) (g a c : GF128) (hg0 : g ≠ 0) (hg1 : g ≠ 1) :
    amdScaleProbability allGF128 s s' g a c ≤ ((d + 2 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  exact amd_scale_probability_gf128 gf128_char2 d j hpow s s' hs hs' g a c hg0 hg1 allGF128 allGF128_pairwiseNeq
    allGF128_length

/-- **IRL-015 over GF(2^128), nothing assumed** (GCM's polynomial is irreducible, Irl/BenOr.lean): a TTL2 sheet whose
point was changed passes with probability at most (d + 2)/2^128 over the AMD code's x. -/
theorem amd_scale_security_gcm (d j : Nat) (hpow : d + 1 = 2 ^ j) (s s' : List GF128) (hs : s.length = d)
    (hs' : s'.length = d) (g a c : GF128) (hg0 : g ≠ 0) (hg1 : g ≠ 1) :
    amdScaleProbability allGF128 s s' g a c ≤ ((d + 2 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  exact amd_scale_security_field d j hpow s s' hs hs' g a c hg0 hg1

end
end Irl
