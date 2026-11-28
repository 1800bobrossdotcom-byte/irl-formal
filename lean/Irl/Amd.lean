module

/-
The AMD offset theorem for Tetelestai's recovery shares (src/tetelestai/shares.js, docs/tetelestai.md,
docs/formal.md section 17), in Lean with no Mathlib. The tag of a secret s = s_1..s_d (d odd) under x is

  t = x^(d+2) + s_1 x + s_2 x^2 + ... + s_d x^d        (amdTag, checked below by amdTag_spec)

and what shares.js relies on (F6.5) is: anyone who changes the encoding without knowing x shifts (s, x, t)
by some offset (Δs, a, c) that doesn't depend on x, and a nonzero offset passes the check for at most d + 1
values of x. This file proves that root count, over any field of characteristic 2 (b + b = 0) with d odd:

  amd_offset_root_bound : every list of distinct x with amdTag s' (x + a) = amdTag s x + c
                          has length at most d + 1, unless s' = s, a = 0 and c = 0.

It's the whole mathematics of the (d+1)/2^128 bound; dividing by |F| is bookkeeping. The proof writes the
check's failure as one polynomial in x of degree at most d + 1 and counts its roots (Irl.Field's bound).
That the polynomial is nonzero when a ≠ 0 is exactly where d odd is needed: the coefficient of x^(d+1) is
(d+2)·a, which in characteristic 2 is a. This is why shares.js blocksFor makes d odd.

SPDX-License-Identifier: Apache-2.0 (Irl/Field.lean adapts Alexander S. Donahue's secmesh-pqsi; this file is IRL's).
-/
public import Irl.Field

namespace Irl

@[expose] public section

variable {F : Type} [SimpleField F]

/-! ### A few more field facts -/

theorem sf_add_mid (a b c d : F) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [SimpleField.add_assoc a b (c + d), ← SimpleField.add_assoc b c d, SimpleField.add_comm b c,
      SimpleField.add_assoc c b d, ← SimpleField.add_assoc a c (b + d)]

theorem sf_add_left_swap (x y z : F) : x + (y + z) = y + (x + z) := by
  rw [← SimpleField.add_assoc, SimpleField.add_comm x y, SimpleField.add_assoc]

theorem sf_neg_unique (a b : F) (h : a + b = 0) : b = -a := by
  calc b = 0 + b := (SimpleField.zero_add b).symm
    _ = (a + -a) + b := by rw [SimpleField.add_neg]
    _ = (-a + a) + b := by rw [SimpleField.add_comm a (-a)]
    _ = -a + (a + b) := SimpleField.add_assoc _ _ _
    _ = -a + 0 := by rw [h]
    _ = -a := sf_add_zero _

theorem sf_neg_add (a b : F) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [sf_add_mid, SimpleField.add_neg, SimpleField.add_neg, SimpleField.zero_add]
  exact (sf_neg_unique (a + b) (-a + -b) h).symm

theorem sf_neg_zero : -(0 : F) = 0 :=
  (sf_neg_unique 0 0 (SimpleField.zero_add 0)).symm

theorem sf_eq_of_add_neg (u v : F) (h : u + -v = 0) : u = v :=
  sf_sub_eq_zero u v (by rw [SimpleField.sub_eq]; exact h)

/-! ### Coefficients -/

/-- Coefficient i of a coefficient list (0 past the end). -/
def coeff : List F → Nat → F
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: p, i + 1 => coeff p i

theorem coeff_oob : ∀ (p : List F) (i : Nat), p.length ≤ i → coeff p i = 0 := by
  intro p
  induction p with
  | nil => intro i _; rfl
  | cons c p ih =>
    intro i h
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by simp at h; omega)

theorem coeff_ext : ∀ (p q : List F), p.length = q.length → (∀ i, coeff p i = coeff q i) → p = q := by
  intro p
  induction p with
  | nil =>
    intro q hlen _
    cases q with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons c p ih =>
    intro q hlen hco
    cases q with
    | nil => simp at hlen
    | cons b q =>
      have h0 : c = b := hco 0
      have hrest : p = q := ih q (by simp at hlen; exact hlen) (fun i => hco (i + 1))
      rw [h0, hrest]

theorem coeff_append_lt : ∀ (p q : List F) (i : Nat), i < p.length → coeff (p ++ q) i = coeff p i := by
  intro p
  induction p with
  | nil => intro q i h; simp at h
  | cons c p ih =>
    intro q i h
    cases i with
    | zero => rfl
    | succ i =>
      show coeff (p ++ q) i = coeff p i
      exact ih q i (by simp at h; omega)

theorem coeff_append_add : ∀ (p q : List F) (i : Nat), coeff (p ++ q) (p.length + i) = coeff q i := by
  intro p
  induction p with
  | nil => intro q i; simp
  | cons c p ih =>
    intro q i
    have hidx : (c :: p).length + i = (p.length + i) + 1 := by simp; omega
    rw [hidx]
    show coeff (p ++ q) (p.length + i) = coeff q i
    exact ih q i

/-! ### n·a, and what it is in characteristic 2 -/

/-- a added to itself n times. -/
def nsmul : Nat → F → F
  | 0, _ => 0
  | n + 1, a => a + nsmul n a

theorem nsmul_odd (char2 : ∀ b : F, b + b = 0) (a : F) : ∀ n, n % 2 = 1 → nsmul n a = a
  | 0, h => by omega
  | 1, _ => by show a + nsmul 0 a = a; show a + 0 = a; exact sf_add_zero a
  | n + 2, h => by
    have hdrop : nsmul (n + 2) a = nsmul n a := by
      show a + (a + nsmul n a) = nsmul n a
      rw [← SimpleField.add_assoc, char2, SimpleField.zero_add]
    rw [hdrop]
    exact nsmul_odd char2 a n (by omega)

/-! ### Polynomial arithmetic, coefficient by coefficient -/

def polyAdd : List F → List F → List F
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: polyAdd p q

theorem polyAdd_eval : ∀ (p q : List F) (x : F),
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  intro p
  induction p with
  | nil => intro q x; show evalPoly q x = evalPoly [] x + evalPoly q x; rw [show evalPoly ([] : List F) x = 0 from rfl, SimpleField.zero_add]
  | cons a p ih =>
    intro q x
    cases q with
    | nil =>
      show evalPoly (a :: p) x = evalPoly (a :: p) x + evalPoly [] x
      rw [show evalPoly ([] : List F) x = 0 from rfl, sf_add_zero]
    | cons b q =>
      show (a + b) + x * evalPoly (polyAdd p q) x
         = (a + x * evalPoly p x) + (b + x * evalPoly q x)
      rw [ih q x, SimpleField.left_distrib, sf_add_mid]

theorem polyAdd_coeff : ∀ (p q : List F) (i : Nat),
    coeff (polyAdd p q) i = coeff p i + coeff q i := by
  intro p
  induction p with
  | nil => intro q i; show coeff q i = coeff ([] : List F) i + coeff q i; rw [show coeff ([] : List F) i = 0 from rfl, SimpleField.zero_add]
  | cons a p ih =>
    intro q i
    cases q with
    | nil =>
      show coeff (a :: p) i = coeff (a :: p) i + coeff ([] : List F) i
      rw [show coeff ([] : List F) i = 0 from rfl, sf_add_zero]
    | cons b q =>
      cases i with
      | zero => rfl
      | succ i => show coeff (polyAdd p q) i = coeff p i + coeff q i; exact ih q i

theorem polyAdd_length_le : ∀ (p q : List F), p.length ≤ q.length → (polyAdd p q).length = q.length := by
  intro p
  induction p with
  | nil => intro q _; rfl
  | cons a p ih =>
    intro q h
    cases q with
    | nil => simp at h
    | cons b q =>
      show (polyAdd p q).length + 1 = q.length + 1
      rw [ih q (by simp at h; omega)]

def polyNeg (p : List F) : List F := p.map Neg.neg

theorem polyNeg_eval : ∀ (p : List F) (x : F), evalPoly (polyNeg p) x = -(evalPoly p x) := by
  intro p
  induction p with
  | nil => intro x; show (0 : F) = -0; exact sf_neg_zero.symm
  | cons c p ih =>
    intro x
    show -c + x * evalPoly (polyNeg p) x = -(c + x * evalPoly p x)
    rw [ih x, sf_mul_neg, sf_neg_add]

theorem polyNeg_coeff : ∀ (p : List F) (i : Nat), coeff (polyNeg p) i = -(coeff p i) := by
  intro p
  induction p with
  | nil => intro i; show (0 : F) = -0; exact sf_neg_zero.symm
  | cons c p ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => show coeff (polyNeg p) i = -(coeff p i); exact ih i

theorem polyNeg_length (p : List F) : (polyNeg p).length = p.length := List.length_map ..

def polySub (p q : List F) : List F := polyAdd p (polyNeg q)

theorem polySub_eval (p q : List F) (x : F) :
    evalPoly (polySub p q) x = evalPoly p x + -(evalPoly q x) := by
  rw [polySub, polyAdd_eval, polyNeg_eval]

theorem polySub_coeff (p q : List F) (i : Nat) :
    coeff (polySub p q) i = coeff p i + -(coeff q i) := by
  rw [polySub, polyAdd_coeff, polyNeg_coeff]

theorem polySub_length (p q : List F) (h : p.length = q.length) : (polySub p q).length = p.length := by
  rw [polySub, polyAdd_length_le p (polyNeg q) (by rw [polyNeg_length]; omega), polyNeg_length, h]

def polyScale (a : F) (p : List F) : List F := p.map (a * ·)

theorem polyScale_eval {a : F} : ∀ (p : List F) (x : F), evalPoly (polyScale a p) x = a * evalPoly p x := by
  intro p
  induction p with
  | nil => intro x; show (0 : F) = a * 0; exact (sf_mul_zero a).symm
  | cons c p ih =>
    intro x
    show a * c + x * evalPoly (polyScale a p) x = a * (c + x * evalPoly p x)
    rw [ih x, SimpleField.left_distrib, ← SimpleField.mul_assoc, SimpleField.mul_comm x a,
        SimpleField.mul_assoc]

theorem polyScale_coeff {a : F} : ∀ (p : List F) (i : Nat), coeff (polyScale a p) i = a * coeff p i := by
  intro p
  induction p with
  | nil => intro i; show (0 : F) = a * 0; exact (sf_mul_zero a).symm
  | cons c p ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => show coeff (polyScale a p) i = a * coeff p i; exact ih i

theorem polyScale_length (a : F) (p : List F) : (polyScale a p).length = p.length := List.length_map ..

/-- (X + a) · p. -/
def mulLinear (a : F) (p : List F) : List F := polyAdd (polyScale a p) (0 :: p)

theorem mulLinear_eval (a : F) (p : List F) (x : F) :
    evalPoly (mulLinear a p) x = (x + a) * evalPoly p x := by
  rw [mulLinear, polyAdd_eval, polyScale_eval]
  show a * evalPoly p x + (0 + x * evalPoly p x) = (x + a) * evalPoly p x
  rw [SimpleField.zero_add, sf_right_distrib, SimpleField.add_comm (a * evalPoly p x)]

theorem mulLinear_length (a : F) (p : List F) : (mulLinear a p).length = p.length + 1 := by
  rw [mulLinear, polyAdd_length_le (polyScale a p) (0 :: p) (by rw [polyScale_length]; simp)]
  simp

theorem mulLinear_coeff0 (a : F) (p : List F) : coeff (mulLinear a p) 0 = a * coeff p 0 := by
  rw [mulLinear, polyAdd_coeff, polyScale_coeff]
  show a * coeff p 0 + 0 = a * coeff p 0
  exact sf_add_zero _

theorem mulLinear_coeff_succ (a : F) (p : List F) (i : Nat) :
    coeff (mulLinear a p) (i + 1) = a * coeff p (i + 1) + coeff p i := by
  rw [mulLinear, polyAdd_coeff, polyScale_coeff]
  rfl

/-- c added to a polynomial's constant term. -/
def addConst (c : F) : List F → List F
  | [] => [c]
  | p0 :: rest => (c + p0) :: rest

theorem addConst_eval (c : F) : ∀ (p : List F) (x : F), evalPoly (addConst c p) x = c + evalPoly p x := by
  intro p x
  cases p with
  | nil =>
    show c + x * evalPoly ([] : List F) x = c + evalPoly ([] : List F) x
    rw [show evalPoly ([] : List F) x = 0 from rfl, sf_mul_zero]
  | cons p0 rest =>
    show (c + p0) + x * evalPoly rest x = c + (p0 + x * evalPoly rest x)
    exact SimpleField.add_assoc ..

theorem addConst_coeff0 (c : F) (p : List F) : coeff (addConst c p) 0 = c + coeff p 0 := by
  cases p with
  | nil => show c = c + 0; exact (sf_add_zero c).symm
  | cons p0 rest => rfl

theorem addConst_coeff_succ (c : F) (p : List F) (i : Nat) :
    coeff (addConst c p) (i + 1) = coeff p (i + 1) := by
  cases p with
  | nil => rfl
  | cons p0 rest => rfl

theorem addConst_length (c : F) (p : List F) (h : p ≠ []) : (addConst c p).length = p.length := by
  cases p with
  | nil => exact absurd rfl h
  | cons p0 rest => rfl

/-! ### Substituting x + a for x -/

/-- The polynomial p(X + a): the same function of x, shifted. -/
def compShift (a : F) : List F → List F
  | [] => []
  | c :: p => addConst c (mulLinear a (compShift a p))

theorem compShift_length (a : F) : ∀ p : List F, (compShift a p).length = p.length := by
  intro p
  induction p with
  | nil => rfl
  | cons c p ih =>
    show (addConst c (mulLinear a (compShift a p))).length = p.length + 1
    rw [addConst_length c _ (by
      intro h
      have := mulLinear_length a (compShift a p)
      rw [h] at this
      simp at this)]
    rw [mulLinear_length, ih]

theorem compShift_eval (a : F) : ∀ (p : List F) (x : F),
    evalPoly (compShift a p) x = evalPoly p (x + a) := by
  intro p
  induction p with
  | nil => intro x; rfl
  | cons c p ih =>
    intro x
    show evalPoly (addConst c (mulLinear a (compShift a p))) x = c + (x + a) * evalPoly p (x + a)
    rw [addConst_eval, mulLinear_eval, ih x]

/-- Substituting x + 0 changes nothing, coefficient by coefficient. -/
theorem compShift_zero_coeff : ∀ (p : List F) (i : Nat), coeff (compShift 0 p) i = coeff p i := by
  intro p
  induction p with
  | nil => intro i; rfl
  | cons c p ih =>
    intro i
    cases i with
    | zero =>
      show coeff (addConst c (mulLinear 0 (compShift 0 p))) 0 = c
      rw [addConst_coeff0, mulLinear_coeff0, sf_zero_mul, sf_add_zero]
    | succ i =>
      show coeff (addConst c (mulLinear 0 (compShift 0 p))) (i + 1) = coeff p i
      rw [addConst_coeff_succ, mulLinear_coeff_succ, sf_zero_mul, SimpleField.zero_add]
      exact ih i

/-- The leading coefficient survives the substitution. -/
theorem compShift_coeff_top (a : F) : ∀ (p : List F) (n : Nat), p.length = n + 1 →
    coeff (compShift a p) n = coeff p n := by
  intro p
  induction p with
  | nil => intro n h; simp at h
  | cons c p ih =>
    intro n h
    have hp : p.length = n := by simp at h; omega
    cases n with
    | zero =>
      show coeff (addConst c (mulLinear a (compShift a p))) 0 = c
      rw [addConst_coeff0, mulLinear_coeff0,
          coeff_oob (compShift a p) 0 (by rw [compShift_length]; omega),
          sf_mul_zero, sf_add_zero]
    | succ m =>
      show coeff (addConst c (mulLinear a (compShift a p))) (m + 1) = coeff p m
      rw [addConst_coeff_succ, mulLinear_coeff_succ,
          coeff_oob (compShift a p) (m + 1) (by rw [compShift_length]; omega),
          sf_mul_zero, SimpleField.zero_add]
      exact ih m hp

/-- The coefficient under the leading one picks up n·a times the leading one: the binomial theorem's
    second term, by induction instead of binomials. -/
theorem compShift_coeff_second (a : F) : ∀ (p : List F) (n : Nat), p.length = n + 2 →
    coeff (compShift a p) n = coeff p n + nsmul (n + 1) (a * coeff p (n + 1)) := by
  intro p
  induction p with
  | nil => intro n h; simp at h
  | cons c p ih =>
    intro n h
    have hp : p.length = n + 1 := by simp at h; omega
    cases n with
    | zero =>
      show coeff (addConst c (mulLinear a (compShift a p))) 0
         = c + nsmul 1 (a * coeff p 0)
      rw [addConst_coeff0, mulLinear_coeff0, compShift_coeff_top a p 0 hp]
      show c + a * coeff p 0 = c + (a * coeff p 0 + nsmul 0 (a * coeff p 0))
      rw [show nsmul 0 (a * coeff p 0) = (0 : F) from rfl, sf_add_zero]
    | succ m =>
      show coeff (addConst c (mulLinear a (compShift a p))) (m + 1)
         = coeff p m + nsmul (m + 2) (a * coeff p (m + 1))
      rw [addConst_coeff_succ, mulLinear_coeff_succ,
          compShift_coeff_top a p (m + 1) hp,
          ih m hp]
      rw [sf_add_left_swap]
      rfl

/-! ### The tag, as a polynomial and as the formula -/

/-- x^n. -/
def powF (x : F) : Nat → F
  | 0 => 1
  | n + 1 => x * powF x n

theorem evalPoly_append : ∀ (p q : List F) (x : F),
    evalPoly (p ++ q) x = evalPoly p x + powF x p.length * evalPoly q x := by
  intro p
  induction p with
  | nil =>
    intro q x
    show evalPoly q x = 0 + powF x 0 * evalPoly q x
    rw [show powF x 0 = (1 : F) from rfl, SimpleField.one_mul, SimpleField.zero_add]
  | cons c p ih =>
    intro q x
    show c + x * evalPoly (p ++ q) x
       = (c + x * evalPoly p x) + powF x (p.length + 1) * evalPoly q x
    rw [ih q x, SimpleField.left_distrib, SimpleField.add_assoc]
    show c + (x * evalPoly p x + x * (powF x p.length * evalPoly q x))
       = c + (x * evalPoly p x + powF x (p.length + 1) * evalPoly q x)
    rw [← SimpleField.mul_assoc]
    rfl

/-- The tag's coefficients: 0, then s_1 .. s_d, then 0, then 1 (for x^(d+2)). -/
def tagPoly (s : List F) : List F := 0 :: (s ++ [0, 1])

/-- Tetelestai's AMD tag: t = x^(d+2) + s_1 x + ... + s_d x^d (shares.js amdTag). -/
def amdTag (s : List F) (x : F) : F := evalPoly (tagPoly s) x

/-- The tag is the formula it says it is. -/
theorem amdTag_spec (s : List F) (x : F) :
    amdTag s x = x * evalPoly s x + powF x (s.length + 2) := by
  show 0 + x * evalPoly (s ++ [0, 1]) x = x * evalPoly s x + powF x (s.length + 2)
  rw [SimpleField.zero_add, evalPoly_append]
  have h01 : evalPoly ([0, 1] : List F) x = x := by
    show 0 + x * (1 + x * evalPoly ([] : List F) x) = x
    rw [show evalPoly ([] : List F) x = 0 from rfl, sf_mul_zero, sf_add_zero,
        SimpleField.zero_add, sf_mul_one]
  rw [h01, SimpleField.left_distrib, SimpleField.mul_comm (powF x s.length) x]
  rfl

theorem tagPoly_length (s : List F) : (tagPoly s).length = s.length + 3 := by
  simp [tagPoly]

theorem tagPoly_coeff0 (s : List F) : coeff (tagPoly s) 0 = 0 := rfl

theorem tagPoly_coeff_lt (s : List F) (i : Nat) (h : i < s.length) :
    coeff (tagPoly s) (i + 1) = coeff s i := by
  show coeff (s ++ [0, 1]) i = coeff s i
  exact coeff_append_lt s [0, 1] i h

theorem tagPoly_coeff_d1 (s : List F) : coeff (tagPoly s) (s.length + 1) = 0 := by
  show coeff (s ++ [0, 1]) s.length = 0
  have := coeff_append_add s ([0, 1] : List F) 0
  rw [Nat.add_zero] at this
  rw [this]
  rfl

theorem tagPoly_coeff_d2 (s : List F) : coeff (tagPoly s) (s.length + 2) = 1 := by
  show coeff (s ++ [0, 1]) (s.length + 1) = 1
  rw [coeff_append_add s ([0, 1] : List F) 1]
  rfl

/-! ### Dropping a zero leading coefficient -/

theorem coeff_dropLast : ∀ (p : List F) (i : Nat), i + 1 < p.length → coeff p.dropLast i = coeff p i := by
  intro p
  induction p with
  | nil => intro i h; simp at h
  | cons c p ih =>
    intro i h
    cases p with
    | nil => simp at h
    | cons c1 p' =>
      show coeff (c :: (c1 :: p').dropLast) i = coeff (c :: c1 :: p') i
      cases i with
      | zero => rfl
      | succ i =>
        show coeff (c1 :: p').dropLast i = coeff (c1 :: p') i
        exact ih i (by simp at h ⊢; omega)

theorem evalPoly_dropLast_of_top_zero :
    ∀ (p : List F) (x : F), coeff p (p.length - 1) = 0 → evalPoly p x = evalPoly p.dropLast x := by
  intro p
  induction p with
  | nil => intro x _; rfl
  | cons c p ih =>
    intro x h
    cases p with
    | nil =>
      have hc : c = 0 := h
      show c + x * evalPoly ([] : List F) x = evalPoly ([] : List F) x
      rw [hc, show evalPoly ([] : List F) x = 0 from rfl, sf_mul_zero, sf_add_zero]
    | cons c1 p' =>
      have htail : coeff (c1 :: p') ((c1 :: p').length - 1) = 0 := by
        have hidx : (c :: c1 :: p').length - 1 = ((c1 :: p').length - 1) + 1 := by simp
        rw [hidx] at h
        exact h
      show c + x * evalPoly (c1 :: p') x = c + x * evalPoly (c1 :: p').dropLast x
      rw [ih x htail]

theorem polyNonzero_of_coeff : ∀ (p : List F) (i : Nat), coeff p i ≠ 0 → PolyNonzero p := by
  intro p
  induction p with
  | nil => intro i h; exact absurd rfl h
  | cons c p ih =>
    intro i h
    cases i with
    | zero => exact Or.inl h
    | succ i => exact Or.inr (ih i h)

/-! ### The offset polynomial and the theorem -/

/-- The check's failure, as one polynomial in x: amdTag s' (x + a) − (amdTag s x + c). -/
def offsetPoly (s s' : List F) (a c : F) : List F :=
  polySub (compShift a (tagPoly s')) (addConst c (tagPoly s))

theorem offsetPoly_length (s s' : List F) (a c : F) (h : s'.length = s.length) :
    (offsetPoly s s' a c).length = s.length + 3 := by
  rw [offsetPoly, polySub_length, compShift_length, tagPoly_length, h]
  rw [compShift_length, tagPoly_length, addConst_length c _ (by simp [tagPoly]), tagPoly_length, h]

theorem offsetPoly_coeff (s s' : List F) (a c : F) (i : Nat) :
    coeff (offsetPoly s s' a c) i
      = coeff (compShift a (tagPoly s')) i + -(coeff (addConst c (tagPoly s)) i) :=
  polySub_coeff ..

/-- An x where the tampered encoding passes is a root. -/
theorem offsetPoly_eval_zero (s s' : List F) (a c : F) (x : F)
    (h : amdTag s' (x + a) = amdTag s x + c) :
    evalPoly (offsetPoly s s' a c) x = 0 := by
  rw [offsetPoly, polySub_eval, compShift_eval, addConst_eval]
  show amdTag s' (x + a) + -(c + amdTag s x) = 0
  rw [h, SimpleField.add_comm (amdTag s x) c, SimpleField.add_neg]

/--
**The AMD offset theorem.** In characteristic 2, with d odd, any offset (s → s', x → x + a, t → t + c)
that isn't (same s, 0, 0) makes the recovery check pass for at most d + 1 values of x. This is F6.5's root
count: with x uniform over GF(2^128), a tampered set of shares passes with probability at most (d+1)/2^128.
-/
theorem amd_offset_root_bound
    (char2 : ∀ b : F, b + b = 0)
    (d : Nat) (hodd : d % 2 = 1)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (a c : F)
    (hoff : ¬(s' = s ∧ a = 0 ∧ c = 0))
    (xs : List F) (hpw : PairwiseNeq xs)
    (hpass : ∀ x ∈ xs, amdTag s' (x + a) = amdTag s x + c) :
    xs.length ≤ d + 1 := by
  -- The failure polynomial D, its trimmed form D' (the x^(d+2) terms cancel), and D's length.
  have hlen : (offsetPoly s s' a c).length = d + 3 := by
    rw [offsetPoly_length s s' a c (by omega)]; omega
  -- The leading coefficient of D is 1 − 1 = 0.
  have htop : coeff (offsetPoly s s' a c) (d + 2) = 0 := by
    rw [offsetPoly_coeff,
        compShift_coeff_top a (tagPoly s') (d + 2) (by rw [tagPoly_length]; omega),
        addConst_coeff_succ]
    have h1 : coeff (tagPoly s') (d + 2) = 1 := by
      have := tagPoly_coeff_d2 s'; rw [hs'] at this; exact this
    have h2 : coeff (tagPoly s) (d + 2) = 1 := by
      have := tagPoly_coeff_d2 s; rw [hs] at this; exact this
    rw [h1, h2, SimpleField.add_neg]
  -- D is nonzero: a coefficient at an index at most d + 1 is nonzero, whichever part of the offset is.
  have hnzat : ∃ w, w ≤ d + 1 ∧ coeff (offsetPoly s s' a c) w ≠ 0 := by
    by_cases ha : a = 0
    · by_cases hss : s' = s
      · -- Only the tag moved: the constant coefficient is −c ≠ 0.
        have hc : c ≠ 0 := fun hc => hoff ⟨hss, ha, hc⟩
        refine ⟨0, by omega, ?_⟩
        rw [offsetPoly_coeff, ha, compShift_zero_coeff, tagPoly_coeff0, SimpleField.zero_add,
            addConst_coeff0, tagPoly_coeff0, sf_add_zero]
        intro h0
        apply hc
        have h1 : c + -c = 0 := SimpleField.add_neg c
        rw [h0, sf_add_zero] at h1
        exact h1
      · -- A share moved: the coefficient where s' and s differ is their difference ≠ 0.
        have hdiff : ∃ i, coeff s' i ≠ coeff s i := by
          apply Classical.byContradiction
          intro hall
          apply hss
          apply coeff_ext s' s (by omega)
          intro i
          apply Classical.byContradiction
          intro hne
          exact hall ⟨i, hne⟩
        obtain ⟨i, hi⟩ := hdiff
        have hilt : i < d := by
          apply Classical.byContradiction
          intro hge
          have h1 : coeff s' i = 0 := coeff_oob s' i (by omega)
          have h2 : coeff s i = 0 := coeff_oob s i (by omega)
          rw [h1, h2] at hi
          exact hi rfl
        refine ⟨i + 1, by omega, ?_⟩
        rw [offsetPoly_coeff, ha, compShift_zero_coeff, addConst_coeff_succ,
            tagPoly_coeff_lt s' i (by omega), tagPoly_coeff_lt s i (by omega)]
        intro h0
        exact hi (sf_eq_of_add_neg _ _ h0)
    · -- x moved: the coefficient of x^(d+1) is (d+2)·a = a ≠ 0, because d is odd. This is why d is odd.
      refine ⟨d + 1, by omega, ?_⟩
      rw [offsetPoly_coeff,
          compShift_coeff_second a (tagPoly s') (d + 1) (by rw [tagPoly_length]; omega),
          addConst_coeff_succ]
      have h1 : coeff (tagPoly s') (d + 1) = 0 := by
        have := tagPoly_coeff_d1 s'; rw [hs'] at this; exact this
      have h2 : coeff (tagPoly s') (d + 2) = 1 := by
        have := tagPoly_coeff_d2 s'; rw [hs'] at this; exact this
      have h3 : coeff (tagPoly s) (d + 1) = 0 := by
        have := tagPoly_coeff_d1 s; rw [hs] at this; exact this
      rw [h1, h2, h3, sf_neg_zero, sf_add_zero, SimpleField.zero_add, sf_mul_one,
          nsmul_odd char2 a (d + 2) (by omega)]
      exact ha
  obtain ⟨w, hw, hwnz⟩ := hnzat
  -- Trim the zero leading coefficient: D' has degree at most d + 1 and the same roots.
  have hlen' : (offsetPoly s s' a c).dropLast.length = d + 2 := by
    rw [List.length_dropLast, hlen]
    omega
  have hnz' : PolyNonzero (offsetPoly s s' a c).dropLast := by
    refine polyNonzero_of_coeff _ w ?_
    rw [coeff_dropLast _ w (by omega)]
    exact hwnz
  have hroots' : ∀ x ∈ xs, evalPoly (offsetPoly s s' a c).dropLast x = 0 := by
    intro x hx
    have heval := offsetPoly_eval_zero s s' a c x (hpass x hx)
    rw [evalPoly_dropLast_of_top_zero (offsetPoly s s' a c) x (by rw [hlen]; simpa using htop)] at heval
    exact heval
  exact poly_root_bound (d + 1) (offsetPoly s s' a c).dropLast xs (by omega) hnz' hpw hroots'

/-! ### Non-vacuity: GF(2) satisfies every hypothesis -/

/-- GF(2): the two-element field, addition xor, multiplication and. -/
instance : SimpleField Bool where
  add a b := xor a b
  sub a b := xor a b
  mul a b := a && b
  neg a := a
  zero := false
  one := true
  inv a := a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  sub_eq := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

example : ∀ b : Bool, b + b = 0 := by decide

/-- d = 1, s = [1], x = 1: t = x³ + s₁x = 1 + 1 = 0. -/
example : amdTag (F := Bool) [true] true = false := by decide

end
end Irl
