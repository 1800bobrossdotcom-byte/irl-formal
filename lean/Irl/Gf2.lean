module

/-
GF(2)[x] as bit-sets: the carry-less product is a commutative ring with XOR (docs/formal.md section 23; the first
stage of GF(2^128) as a `SimpleField`, claims ledger C26).

Every bound in Irl/Mac.lean and Irl/Amd.lean is about a field F; mac.js and shares.js compute in GF(2^128), where an
element is a Nat below 2^128, addition is XOR and multiplication is `Gcm.lean`'s shift-and-reduce `mulmod`. Joining the
two — hornerFold to macTagMod — needs GF(2^128) itself as a `SimpleField` in Lean, and that is built in stages (the
plan in docs/formal.md section 22). This file is stage 1: polynomials over GF(2) as bit-sets in a Nat (bit i the
coefficient of x^i), their sum XOR, and their product `pmul`, the carry-less product

  pmul a b = XOR over the set bits i of a of b·x^i     (b <<< i),

with the ring laws proved: `pmul` is associative and commutative, distributes over XOR on both sides, has 1 as its unit
and 0 as its zero. Stage 2 (division with remainder by a fixed polynomial, so that the numbers below 2^128 with
`mulmod` form a commutative ring and `mulmod` is `pmul` reduced) and stage 3 (inverses, which need the polynomial
irreducible) are not here.

The product is defined as a fold over a bound N on a's bit length (`pmulN`), and every bound at or past the bit length
gives the same number (`pmulN_of_lt`); `pmul a b` takes N = log2 a + 1, the bit length. The laws are proved by induction on the
bound, decomposing a as its low N bits XOR its bit N (`mod_xor_bit`), with the two shift lemmas doing the work:
pmul (a <<< k) b = pmul a (b <<< k) = pmul a b <<< k.
-/

namespace Irl

@[expose] public section

/-- The carry-less product summed over the bits of a below N: XOR over i < N with bit i of a set, of b·x^i. -/
def pmulN (N a b : Nat) : Nat :=
  (List.range N).foldr (fun i acc => (if a.testBit i then b <<< i else 0) ^^^ acc) 0

/-- The carry-less product of two polynomials over GF(2) held as bit-sets; a < 2^(log2 a + 1), so that bound covers
every bit of a, and the kernel can compute the product at GF(2^128)'s sizes (129 terms, not 2^128). -/
def pmul (a b : Nat) : Nat := pmulN (a.log2 + 1) a b

/-! ### Bit-level helpers -/

theorem xor_mid (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

theorem ite_xor_cond (p q : Bool) (t : Nat) :
    (if (p ^^ q) = true then t else 0) = (if p = true then t else 0) ^^^ (if q = true then t else 0) := by
  cases p <;> cases q <;> simp

theorem ite_xor_val (c : Bool) (x y : Nat) :
    (if c = true then x ^^^ y else 0) = (if c = true then x else 0) ^^^ (if c = true then y else 0) := by
  cases c <;> simp

theorem ite_shiftLeft (c : Bool) (x k : Nat) :
    (if c = true then x <<< k else 0) = (if c = true then x else 0) <<< k := by
  cases c <;> simp [Nat.zero_shiftLeft]

/-- A number below 2^(N+1) is its low N bits XOR its bit N. -/
theorem mod_xor_bit (a N : Nat) (h : a < 2 ^ (N + 1)) :
    a % 2 ^ N ^^^ (if a.testBit N then 2 ^ N else 0) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  have hhigh : ∀ j, N < j → a.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hj))
  cases hN : a.testBit N with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.xor_false]
    by_cases hi : i < N
    · simp [hi]
    · by_cases hiN : i = N
      · subst hiN; simp [hN]
      · simp [hi, hhigh i (by omega)]
  | true =>
    simp only [↓reduceIte, Nat.testBit_two_pow]
    by_cases hi : i < N
    · have : ¬ N = i := by omega
      simp [hi, this]
    · by_cases hiN : N = i
      · subst hiN; simp [hN]
      · simp [hi, hiN, hhigh i (by omega)]

theorem foldr_xor_init (t : Nat → Nat) : ∀ (l : List Nat) (c : Nat),
    l.foldr (fun i acc => t i ^^^ acc) c = l.foldr (fun i acc => t i ^^^ acc) 0 ^^^ c := by
  intro l
  induction l with
  | nil => intro c; simp
  | cons i l ih => intro c; simp only [List.foldr_cons]; rw [ih, Nat.xor_assoc]

/-! ### The fold, one bit at a time -/

theorem pmulN_zero (a b : Nat) : pmulN 0 a b = 0 := rfl

theorem pmulN_succ (N a b : Nat) :
    pmulN (N + 1) a b = pmulN N a b ^^^ (if a.testBit N then b <<< N else 0) := by
  unfold pmulN
  rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.xor_zero]
  exact foldr_xor_init (fun i => if a.testBit i then b <<< i else 0) _ _

theorem pmulN_zero_right (N a : Nat) : pmulN N a 0 = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pmulN_succ, ih, Nat.zero_shiftLeft, ite_self, Nat.xor_zero]

theorem pmulN_zero_left (N b : Nat) : pmulN N 0 b = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pmulN_succ, ih, Nat.zero_testBit]; simp

theorem pmulN_xor_left (N a a' b : Nat) : pmulN N (a ^^^ a') b = pmulN N a b ^^^ pmulN N a' b := by
  induction N with
  | zero => rw [pmulN_zero, pmulN_zero, pmulN_zero, Nat.xor_zero]
  | succ N ih =>
    rw [pmulN_succ, pmulN_succ, pmulN_succ, ih, Nat.testBit_xor, ite_xor_cond, xor_mid]

theorem pmulN_xor_right (N a b b' : Nat) : pmulN N a (b ^^^ b') = pmulN N a b ^^^ pmulN N a b' := by
  induction N with
  | zero => rw [pmulN_zero, pmulN_zero, pmulN_zero, Nat.xor_zero]
  | succ N ih =>
    rw [pmulN_succ, pmulN_succ, pmulN_succ, ih, Nat.shiftLeft_xor_distrib, ite_xor_val, xor_mid]

theorem pmulN_shiftLeft_right (N a b k : Nat) : pmulN N a (b <<< k) = pmulN N a b <<< k := by
  induction N with
  | zero => rw [pmulN_zero, pmulN_zero, Nat.zero_shiftLeft]
  | succ N ih =>
    rw [pmulN_succ, pmulN_succ, ih, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.add_comm k N,
      Nat.shiftLeft_add, ite_shiftLeft]

theorem pmulN_shiftLeft_left (N a b : Nat) : pmulN (N + 1) (a <<< 1) b = pmulN N a b <<< 1 := by
  induction N with
  | zero =>
    rw [pmulN_succ, pmulN_zero, pmulN_zero, Nat.zero_shiftLeft, Nat.zero_xor]
    simp [Nat.testBit_shiftLeft]
  | succ N ih =>
    rw [pmulN_succ, ih, pmulN_succ, Nat.shiftLeft_xor_distrib, Nat.testBit_shiftLeft]
    simp only [ge_iff_le, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
    rw [Nat.shiftLeft_add, ite_shiftLeft]

/-- Every bound at or past the bit length gives the same product. -/
theorem pmulN_of_lt (N M a b : Nat) (ha : a < 2 ^ N) (hNM : N ≤ M) : pmulN M a b = pmulN N a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, pmulN_succ, ih (Nat.le_add_right N k)]
    have : a.testBit (N + k) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_add_right N k)))
    rw [this]
    simp

theorem pmul_eq (N a b : Nat) (ha : a < 2 ^ N) : pmul a b = pmulN N a b := by
  unfold pmul
  by_cases h : N ≤ a.log2 + 1
  · exact pmulN_of_lt N (a.log2 + 1) a b ha h
  · exact (pmulN_of_lt (a.log2 + 1) N a b Nat.lt_log2_self (Nat.le_of_lt (Nat.lt_of_not_le h))).symm

/-- The low bits only matter: a's bits below N. -/
theorem pmulN_mod (N M a b : Nat) (hNM : N ≤ M) : pmulN N (a % 2 ^ M) b = pmulN N a b := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pmulN_succ, pmulN_succ, ih (Nat.le_of_succ_le hNM), Nat.testBit_mod_two_pow]
    have : decide (N < M) = true := decide_eq_true (Nat.lt_of_succ_le hNM)
    rw [this, Bool.true_and]

/-- The product of a's bits below N with a number below 2^M is below 2^(N+M). -/
theorem pmulN_lt (N M a b : Nat) (hb : b < 2 ^ M) : pmulN N a b < 2 ^ (N + M) := by
  induction N with
  | zero => rw [pmulN_zero, Nat.zero_add]; exact Nat.two_pow_pos M
  | succ N ih =>
    rw [pmulN_succ]
    apply Nat.xor_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · cases a.testBit N with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.two_pow_pos _
      | true =>
        simp only [↓reduceIte]
        rw [Nat.shiftLeft_eq]
        calc b * 2 ^ N < 2 ^ M * 2 ^ N := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos N)
          _ = 2 ^ (M + N) := (Nat.pow_add 2 M N).symm
          _ ≤ 2 ^ (N + 1 + M) := Nat.pow_le_pow_right (by decide) (by omega)

/-! ### The ring laws of the carry-less product -/

theorem pmul_zero_left (b : Nat) : pmul 0 b = 0 := pmulN_zero_left _ b

theorem pmul_zero_right (a : Nat) : pmul a 0 = 0 := pmulN_zero_right _ a

/-- Left distributivity over XOR. -/
theorem pmul_xor_left (a a' b : Nat) : pmul (a ^^^ a') b = pmul a b ^^^ pmul a' b := by
  have h1 : a < 2 ^ (a + a') := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a a'))
  have h2 : a' < 2 ^ (a + a') := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (Nat.le_add_left a' a))
  rw [pmul_eq (a + a') _ _ (Nat.xor_lt_two_pow h1 h2), pmul_eq (a + a') _ _ h1, pmul_eq (a + a') _ _ h2, pmulN_xor_left]

/-- Right distributivity over XOR. -/
theorem pmul_xor_right (a b b' : Nat) : pmul a (b ^^^ b') = pmul a b ^^^ pmul a b' := by
  exact pmulN_xor_right _ a b b'

theorem pmul_shiftLeft_right (a b k : Nat) : pmul a (b <<< k) = pmul a b <<< k := pmulN_shiftLeft_right _ a b k

theorem pmul_shiftLeft_left_one (a b : Nat) : pmul (a <<< 1) b = pmul a b <<< 1 := by
  have h : a <<< 1 < 2 ^ (a + 1) := by
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by decide)
  rw [pmul_eq (a + 1) _ _ h, pmul_eq a a b Nat.lt_two_pow_self]
  exact pmulN_shiftLeft_left a a b

/-- Shifting either factor shifts the product: x^k·a · b = a · x^k·b = x^k·(a·b). -/
theorem pmul_shiftLeft_left (a b k : Nat) : pmul (a <<< k) b = pmul a b <<< k := by
  induction k with
  | zero => rw [Nat.shiftLeft_zero, Nat.shiftLeft_zero]
  | succ k ih => rw [Nat.shiftLeft_add, pmul_shiftLeft_left_one, ih, ← Nat.shiftLeft_add]

theorem pmul_one_left (b : Nat) : pmul 1 b = b := by
  rw [pmul_eq 1 1 b (by decide), pmulN_succ, pmulN_zero, Nat.zero_xor]
  simp

theorem pmul_one_right (a : Nat) : pmul a 1 = a := by
  have key : ∀ (N a : Nat), a < 2 ^ N → pmulN N a 1 = a := by
    intro N
    induction N with
    | zero =>
      intro a ha
      have : a = 0 := by simpa using ha
      subst this
      rfl
    | succ N ih =>
      intro a ha
      have h1 : pmulN N a 1 = a % 2 ^ N := by
        rw [← pmulN_mod N N a 1 (Nat.le_refl N)]
        exact ih (a % 2 ^ N) (Nat.mod_lt _ (Nat.two_pow_pos N))
      rw [pmulN_succ, h1, Nat.one_shiftLeft]
      exact mod_xor_bit a N ha
  exact key (a.log2 + 1) a Nat.lt_log2_self

/-- The product with a single power of x. -/
theorem pmul_pow_left (N b : Nat) : pmul (2 ^ N) b = b <<< N := by
  rw [← Nat.one_shiftLeft, pmul_shiftLeft_left, pmul_one_left]

theorem pmul_pow_right (a N : Nat) : pmul a (2 ^ N) = a <<< N := by
  rw [← Nat.one_shiftLeft, pmul_shiftLeft_right, pmul_one_right]

/-- **Commutativity.** -/
theorem pmul_comm (a b : Nat) : pmul a b = pmul b a := by
  have key : ∀ (N a : Nat), a < 2 ^ N → ∀ b, pmul a b = pmul b a := by
    intro N
    induction N with
    | zero =>
      intro a ha b
      have : a = 0 := by simpa using ha
      subst this
      rw [pmul_zero_left, pmul_zero_right]
    | succ N ih =>
      intro a ha b
      rw [← mod_xor_bit a N ha, pmul_xor_left, pmul_xor_right, ih (a % 2 ^ N) (Nat.mod_lt _ (Nat.two_pow_pos N)) b]
      congr 1
      cases a.testBit N with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [pmul_zero_left, pmul_zero_right]
      | true => simp only [↓reduceIte]; rw [pmul_pow_left, pmul_pow_right]
  exact key a a Nat.lt_two_pow_self b

/-- **Associativity.** -/
theorem pmul_assoc (a b c : Nat) : pmul (pmul a b) c = pmul a (pmul b c) := by
  have key : ∀ (N a : Nat), a < 2 ^ N → ∀ b c, pmul (pmul a b) c = pmul a (pmul b c) := by
    intro N
    induction N with
    | zero =>
      intro a ha b c
      have : a = 0 := by simpa using ha
      subst this
      rw [pmul_zero_left, pmul_zero_left, pmul_zero_left]
    | succ N ih =>
      intro a ha b c
      rw [← mod_xor_bit a N ha, pmul_xor_left, pmul_xor_left, pmul_xor_left,
        ih (a % 2 ^ N) (Nat.mod_lt _ (Nat.two_pow_pos N)) b c]
      congr 1
      cases a.testBit N with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [pmul_zero_left, pmul_zero_left, pmul_zero_left]
      | true => simp only [↓reduceIte]; rw [pmul_pow_left, pmul_pow_left, pmul_shiftLeft_left]
  exact key a a Nat.lt_two_pow_self b c

/-- Spot checks the kernel computes: (x + 1)² = x² + 1 in characteristic 2; x · x^127 = x^128, before any reduction
(Gcm.lean's `mulmod gcmPoly 2 (1 <<< 127) = 135` is this product reduced by x^128 + x^7 + x^2 + x + 1). -/
example : pmul 3 3 = 5 := by decide +kernel
example : pmul 2 (1 <<< 127) = 1 <<< 128 := by decide +kernel

end
end Irl
