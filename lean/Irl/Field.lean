module

/-
The root-count bound behind Tetelestai's one-time MAC and recovery shares (docs/formal.md, section 17), in Lean
with no Mathlib: over any field, a nonzero polynomial of degree at most d has at most d distinct roots.

Adapted from Alexander S. Donahue's secmesh-pqsi (github.com/0thernes/secmesh-pqsi,
lean/SecMeshPQSI/InfoTheoretic.lean, Apache-2.0): the SimpleField axioms, the helper lemmas, evalPoly,
divByLinear (synthetic division) and the induction are his, lightly renamed; Irl/Amd.lean builds IRL's own
AMD offset theorem on top. SPDX-License-Identifier: Apache-2.0.
-/

namespace Irl

@[expose] public section

/-- A field, axiomatised from scratch: what GF(2^128) is (src/tetelestai/field.js), and nothing more. -/
class SimpleField (F : Type) extends Add F, Sub F, Mul F, Neg F, Zero F, One F where
  inv : F → F
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, 0 + a = a
  add_neg : ∀ a : F, a + (-a) = 0
  sub_eq : ∀ a b : F, a - b = a + (-b)
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, 1 * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : F) ≠ 1
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1

variable {F : Type} [SimpleField F]

theorem sf_add_zero (a : F) : a + 0 = a := by
  rw [SimpleField.add_comm, SimpleField.zero_add]

theorem sf_mul_one (a : F) : a * 1 = a := by
  rw [SimpleField.mul_comm, SimpleField.one_mul]

theorem sf_right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [SimpleField.mul_comm, SimpleField.left_distrib, SimpleField.mul_comm c a, SimpleField.mul_comm c b]

theorem sf_add_left_cancel (a b c : F) (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← SimpleField.add_assoc, ← SimpleField.add_assoc, SimpleField.add_comm (-a) a,
      SimpleField.add_neg, SimpleField.zero_add, SimpleField.zero_add] at h1
  exact h1

theorem sf_mul_zero (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← SimpleField.left_distrib, SimpleField.zero_add, sf_add_zero]
  exact sf_add_left_cancel (a * 0) (a * 0) 0 h

theorem sf_zero_mul (a : F) : 0 * a = 0 := by
  rw [SimpleField.mul_comm]; exact sf_mul_zero a

theorem sf_neg_mul (a b : F) : (-a) * b = -(a * b) := by
  apply sf_add_left_cancel (a * b)
  rw [← sf_right_distrib, SimpleField.add_neg, sf_zero_mul, SimpleField.add_neg]

theorem sf_mul_neg (a b : F) : a * (-b) = -(a * b) := by
  rw [SimpleField.mul_comm, sf_neg_mul, SimpleField.mul_comm]

theorem sf_sub_self (a : F) : a - a = 0 := by
  rw [SimpleField.sub_eq, SimpleField.add_neg]

/-- A field has no zero divisors. -/
theorem sf_integral (a b : F) (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : SimpleField.inv a * (a * b) = SimpleField.inv a * 0 := congrArg (SimpleField.inv a * ·) hab
    rw [← SimpleField.mul_assoc, SimpleField.mul_comm (SimpleField.inv a) a,
        SimpleField.mul_inv_cancel a ha, SimpleField.one_mul, sf_mul_zero] at h1
    exact h1

theorem sf_sub_eq_zero (a b : F) : a - b = 0 → a = b := by
  intro h
  rw [SimpleField.sub_eq] at h
  have h1 : (a + -b) + b = 0 + b := congrArg (· + b) h
  rw [SimpleField.add_assoc, SimpleField.add_comm (-b) b, SimpleField.add_neg,
      sf_add_zero, SimpleField.zero_add] at h1
  exact h1

/-- A polynomial as its coefficients, lowest first: `evalPoly [c0, c1, c2] x = c0 + x*(c1 + x*(c2 + x*0))`. -/
def evalPoly : List F → F → F
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- At least one coefficient isn't zero. -/
def PolyNonzero : List F → Prop
  | [] => False
  | c :: cs => c ≠ 0 ∨ PolyNonzero cs

/-- Synthetic division: the quotient of p by (X − r), coefficient by coefficient. -/
def divByLinear (r : F) : List F → List F
  | [] => []
  | [_] => []
  | _ :: c1 :: cs =>
    let qTail := divByLinear r (c1 :: cs)
    evalPoly (c1 :: cs) r :: qTail

theorem divByLinear_spec (r x : F) :
    ∀ p : List F, evalPoly p x = evalPoly p r + (x - r) * evalPoly (divByLinear r p) x := by
  intro p
  induction p with
  | nil => simp [evalPoly, divByLinear, sf_mul_zero, SimpleField.zero_add]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [evalPoly, divByLinear, sf_mul_zero, sf_add_zero]
    | cons c1 cs' =>
      change c + x * evalPoly (c1 :: cs') x =
             (c + r * evalPoly (c1 :: cs') r) +
               (x - r) * (evalPoly (c1 :: cs') r + x * evalPoly (divByLinear r (c1 :: cs')) x)
      rw [ih]
      have h1 : x * (evalPoly (c1 :: cs') r + (x - r) * evalPoly (divByLinear r (c1 :: cs')) x) =
          x * evalPoly (c1 :: cs') r + x * ((x - r) * evalPoly (divByLinear r (c1 :: cs')) x) :=
        SimpleField.left_distrib _ _ _
      rw [h1]
      have h2 : (x - r) * (evalPoly (c1 :: cs') r + x * evalPoly (divByLinear r (c1 :: cs')) x) =
          (x - r) * evalPoly (c1 :: cs') r + (x - r) * (x * evalPoly (divByLinear r (c1 :: cs')) x) :=
        SimpleField.left_distrib _ _ _
      rw [h2]
      have hcomm : (x - r) * (x * evalPoly (divByLinear r (c1 :: cs')) x) =
                   x * ((x - r) * evalPoly (divByLinear r (c1 :: cs')) x) := by
        rw [← SimpleField.mul_assoc, SimpleField.mul_comm (x - r) x, SimpleField.mul_assoc]
      rw [hcomm]
      have hxr : r * evalPoly (c1 :: cs') r + (x - r) * evalPoly (c1 :: cs') r =
                 x * evalPoly (c1 :: cs') r := by
        rw [← sf_right_distrib, SimpleField.sub_eq, SimpleField.add_comm x (-r),
            ← SimpleField.add_assoc, SimpleField.add_neg, SimpleField.zero_add]
      rw [SimpleField.add_assoc c (r * evalPoly (c1 :: cs') r),
          ← SimpleField.add_assoc (r * evalPoly (c1 :: cs') r), hxr,
          ← SimpleField.add_assoc c]

theorem divByLinear_length (r : F) :
    ∀ p : List F, (divByLinear r p).length = p.length - 1 := by
  intro p
  induction p with
  | nil => rfl
  | cons _ cs ih =>
    cases cs with
    | nil => rfl
    | cons _ _ =>
      simp only [divByLinear, List.length] at ih ⊢
      omega

theorem divByLinear_nonzero (r : F) :
    ∀ p : List F, PolyNonzero p → evalPoly p r = 0 → PolyNonzero (divByLinear r p) := by
  intro p
  induction p with
  | nil => intro h; exact False.elim h
  | cons c cs ih =>
    intro hnz hroot
    cases cs with
    | nil =>
      simp only [evalPoly, sf_mul_zero, sf_add_zero] at hroot
      cases hnz with
      | inl hc => exact False.elim (hc hroot)
      | inr hf => exact False.elim hf
    | cons c1 cs' =>
      simp only [divByLinear, PolyNonzero]
      by_cases hval : evalPoly (c1 :: cs') r = 0
      · right
        have hnz_tail : PolyNonzero (c1 :: cs') := by
          cases hnz with
          | inl hc =>
            have hr0 : c + r * evalPoly (c1 :: cs') r = 0 := hroot
            rw [hval, sf_mul_zero, sf_add_zero] at hr0
            exact False.elim (hc hr0)
          | inr ht => exact ht
        exact ih hnz_tail hval
      · exact Or.inl hval

/-- No two entries alike. -/
def PairwiseNeq {α : Type} : List α → Prop
  | [] => True
  | a :: rest => (∀ b ∈ rest, a ≠ b) ∧ PairwiseNeq rest

/-- Over any field, a nonzero polynomial of degree at most d has at most d distinct roots. -/
theorem poly_root_bound :
    ∀ (d : Nat) (p : List F) (roots : List F),
      p.length ≤ d + 1 →
      PolyNonzero p →
      PairwiseNeq roots →
      (∀ r ∈ roots, evalPoly p r = 0) →
      roots.length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro p roots hlen hnz _ hroots
    cases roots with
    | nil => exact Nat.le_refl 0
    | cons r _ =>
      exfalso
      have hr : evalPoly p r = 0 := hroots r (List.Mem.head _)
      cases p with
      | nil => exact hnz
      | cons c cs =>
        cases cs with
        | nil =>
          simp only [evalPoly, sf_mul_zero, sf_add_zero] at hr
          cases hnz with
          | inl hc => exact hc hr
          | inr hf => exact hf
        | cons _ _ =>
          simp only [List.length] at hlen; omega
  | succ d ih =>
    intro p roots hlen hnz hpw hroots
    cases roots with
    | nil => exact Nat.zero_le _
    | cons r rest =>
      have hr : evalPoly p r = 0 := hroots r (List.Mem.head _)
      let q := divByLinear r p
      have hqlen : q.length ≤ d + 1 := by
        show (divByLinear r p).length ≤ d + 1
        rw [divByLinear_length r p]; omega
      have hqnz : PolyNonzero q := divByLinear_nonzero r p hnz hr
      have hqroots : ∀ x ∈ rest, evalPoly q x = 0 := by
        intro x hx
        have hpx : evalPoly p x = 0 := hroots x (List.Mem.tail r hx)
        have hspec := divByLinear_spec r x p
        rw [hpx, hr, SimpleField.zero_add] at hspec
        cases sf_integral (x - r) (evalPoly q x) hspec.symm with
        | inl hxr =>
          have hxeq : x = r := sf_sub_eq_zero x r hxr
          exact False.elim (hpw.1 x hx hxeq.symm)
        | inr hqx => exact hqx
      have hrest : rest.length ≤ d := ih q rest hqlen hqnz hpw.2 hqroots
      simp only [List.length]; omega

end
end Irl
