module

/-
GF(2^128) as a field in Lean, stage 2: division with remainder, the quotient ring, and Gcm.lean's `mulmod` as the
product reduced (docs/formal.md section 24; claims ledger C27).

Stage 1 (Irl/Gf2.lean) made GF(2)[x] a ring on bit-sets. Here a polynomial f ≠ 0 divides: `pdivmod a f` cancels a's
top bit with f·x^(deg a − deg f) until what is left is below 2^deg f, and returns the quotient and the remainder
(`pdivmod_spec`: a = q·f ⊕ r with r < 2^deg f). The remainder is unique (`prem_unique`), because a nonzero multiple of
f has its top bit at or past deg f (`pmul_testBit_top`). From uniqueness every law follows at once: the remainder of a
sum is the sum of the remainders, the remainder of a product does not change when a factor is reduced first, and so the
numbers below 2^deg f with XOR and `pmulmod f a b = prem (pmul a b) f` are a commutative ring (`pmulmod_assoc`,
`pmulmod_comm`, `pmulmod_one`, `pmulmod_xor`, closed by `pmulmod_lt`).

The last theorems are the point of the stage: for f of degree 128, Gcm.lean's shift-and-reduce loop computes exactly
this product (`mulmod_eq_pmulmod`), so on the numbers below 2^128 — GF(2^128)'s elements as field.js, mac.js and the
vectors hold them — `mulmod gcmPoly` is associative and commutative, distributes over XOR and has 1 as its unit
(`mulmod_gcm_assoc`, `mulmod_gcm_comm`, `mulmod_gcm_xor`, `mulmod_gcm_one`). What is still missing for a field is the
inverse of every nonzero element (stage 3), which needs gcmPoly irreducible.
-/
public import Irl.Gf2
public import Irl.Gcm

namespace Irl

@[expose] public section

/-! ### XOR helpers -/

theorem xor_cancel (a b : Nat) (h : a ^^^ b = 0) : a = b := by
  have := congrArg (fun x => x ^^^ b) h
  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
  exact this

theorem xor_swap (a b c d : Nat) (h : a ^^^ b = c ^^^ d) : a ^^^ c = b ^^^ d := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_xor] at hi
  rw [Nat.testBit_xor, Nat.testBit_xor]
  revert hi
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> decide

/-- Two numbers below 2^(L+1) with bit L set: their XOR is below 2^L. -/
theorem xor_lt_of_top (a b L : Nat) (ha : a < 2 ^ (L + 1)) (hb : b < 2 ^ (L + 1))
    (hta : a.testBit L = true) (htb : b.testBit L = true) : a ^^^ b < 2 ^ L := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor]
  by_cases h : i = L
  · subst h; rw [hta, htb]; rfl
  · have hi' : L + 1 ≤ i := by omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi')),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi'))]
    rfl

/-! ### The top bit of a product -/

/-- The bits of a below N+1 times a number below 2^M stay below 2^(N+M). -/
theorem pmulN_lt_succ (N M a b : Nat) (hb : b < 2 ^ M) : pmulN (N + 1) a b < 2 ^ (N + M) := by
  induction N with
  | zero =>
    rw [pmulN_succ, pmulN_zero, Nat.zero_xor, Nat.zero_add]
    cases a.testBit 0 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.two_pow_pos M
    | true => simp only [↓reduceIte, Nat.shiftLeft_zero]; exact hb
  | succ N ih =>
    rw [pmulN_succ]
    apply Nat.xor_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · cases a.testBit (N + 1) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.two_pow_pos _
      | true =>
        simp only [↓reduceIte]
        rw [Nat.shiftLeft_eq]
        calc b * 2 ^ (N + 1) < 2 ^ M * 2 ^ (N + 1) := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
          _ = 2 ^ (M + (N + 1)) := (Nat.pow_add 2 M (N + 1)).symm
          _ = 2 ^ (N + 1 + M) := by rw [Nat.add_comm]

/-- A product is below 2^(deg a + deg b + 1). -/
theorem pmul_lt (a b : Nat) : pmul a b < 2 ^ (a.log2 + b.log2 + 1) := by
  rw [pmul_eq (a.log2 + 1) a b Nat.lt_log2_self]
  have h := pmulN_lt_succ a.log2 (b.log2 + 1) a b Nat.lt_log2_self
  rw [show a.log2 + (b.log2 + 1) = a.log2 + b.log2 + 1 by omega] at h
  exact h

/-- The product of two nonzero polynomials has its top bit at the sum of the degrees. -/
theorem pmul_testBit_top (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) : (pmul a b).testBit (a.log2 + b.log2) = true := by
  have hdec := mod_xor_bit a a.log2 Nat.lt_log2_self
  rw [Nat.testBit_log2 ha] at hdec
  simp only [↓reduceIte] at hdec
  have key : pmul a b = pmul (a % 2 ^ a.log2 ^^^ 2 ^ a.log2) b := by rw [hdec]
  rw [key, pmul_xor_left, pmul_pow_left, Nat.testBit_xor, Nat.testBit_shiftLeft]
  have hlow : (pmul (a % 2 ^ a.log2) b).testBit (a.log2 + b.log2) = false := by
    apply Nat.testBit_lt_two_pow
    cases hla : a.log2 with
    | zero =>
      have : a % 2 ^ 0 = 0 := by rw [Nat.pow_zero]; exact Nat.mod_one a
      rw [this, pmul_zero_left]
      exact Nat.two_pow_pos _
    | succ N =>
      have hmod : a % 2 ^ (N + 1) < 2 ^ (N + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [pmul_eq (N + 1) _ b hmod]
      have h := pmulN_lt_succ N (b.log2 + 1) (a % 2 ^ (N + 1)) b Nat.lt_log2_self
      rw [show N + (b.log2 + 1) = N + 1 + b.log2 by omega] at h
      exact h
  rw [hlow]
  simp [Nat.testBit_log2 hb]

/-- A nonzero multiple of f is not below 2^deg f. -/
theorem pmul_not_lt (q f : Nat) (hq : q ≠ 0) (hf : f ≠ 0) : ¬ pmul q f < 2 ^ f.log2 := by
  intro hlt
  have htop := pmul_testBit_top q f hq hf
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))] at htop
  exact Bool.false_ne_true htop

/-! ### Division with remainder -/

/-- Cancel a's top bit with f·x^(deg a − deg f) until a is below 2^deg f; the quotient collects the shifts. -/
def pdivmodGo (f : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, a, q => (q, a)
  | fuel + 1, a, q =>
    if a < 2 ^ f.log2 then (q, a)
    else pdivmodGo f fuel (a ^^^ (f <<< (a.log2 - f.log2))) (q ^^^ (1 <<< (a.log2 - f.log2)))

/-- Quotient and remainder of a by f (f ≠ 0); a's own size is fuel enough. -/
def pdivmod (a f : Nat) : Nat × Nat := pdivmodGo f (a + 1) a 0

def pquot (a f : Nat) : Nat := (pdivmod a f).1

/-- The remainder: a reduced by f. -/
def prem (a f : Nat) : Nat := (pdivmod a f).2

theorem pdivmodGo_succ (f fuel a q : Nat) :
    pdivmodGo f (fuel + 1) a q = if a < 2 ^ f.log2 then (q, a)
      else pdivmodGo f fuel (a ^^^ (f <<< (a.log2 - f.log2))) (q ^^^ (1 <<< (a.log2 - f.log2))) := rfl

theorem pdivmodGo_zero (f fuel q : Nat) : pdivmodGo f fuel 0 q = (q, 0) := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [pdivmodGo_succ, ite_eq_left (Nat.two_pow_pos _)]

/-- Each step keeps q·f ⊕ a and lowers a's degree, so the loop ends below 2^deg f with the invariant intact. -/
theorem pdivmodGo_spec (f : Nat) (hf : f ≠ 0) : ∀ (fuel a q : Nat), a.log2 < fuel →
    pmul (pdivmodGo f fuel a q).1 f ^^^ (pdivmodGo f fuel a q).2 = pmul q f ^^^ a ∧
      (pdivmodGo f fuel a q).2 < 2 ^ f.log2 := by
  intro fuel
  induction fuel with
  | zero => intro a q h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro a q h
    rw [pdivmodGo_succ]
    by_cases hlt : a < 2 ^ f.log2
    · rw [ite_eq_left hlt]
      exact ⟨rfl, hlt⟩
    · rw [ite_eq_right hlt]
      have ha0 : a ≠ 0 := by
        intro h0; rw [h0] at hlt; exact hlt (Nat.two_pow_pos _)
      have hdeg : f.log2 ≤ a.log2 := Nat.le_of_not_lt (fun hl => hlt ((Nat.log2_lt ha0).mp hl))
      -- the shifted f sits under a's top bit, and the two top bits cancel
      have hs : f.log2 + (a.log2 - f.log2) = a.log2 := by omega
      have hfs_lt : f <<< (a.log2 - f.log2) < 2 ^ (a.log2 + 1) := by
        rw [Nat.shiftLeft_eq]
        calc f * 2 ^ (a.log2 - f.log2) < 2 ^ (f.log2 + 1) * 2 ^ (a.log2 - f.log2) :=
              Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
          _ = 2 ^ (f.log2 + 1 + (a.log2 - f.log2)) := (Nat.pow_add 2 _ _).symm
          _ = 2 ^ (a.log2 + 1) := by rw [show f.log2 + 1 + (a.log2 - f.log2) = a.log2 + 1 by omega]
      have hfs_top : (f <<< (a.log2 - f.log2)).testBit a.log2 = true := by
        rw [Nat.testBit_shiftLeft, show a.log2 - (a.log2 - f.log2) = f.log2 by omega, Nat.testBit_log2 hf]
        simp [show a.log2 ≥ a.log2 - f.log2 by omega]
      have ha' : a ^^^ (f <<< (a.log2 - f.log2)) < 2 ^ a.log2 :=
        xor_lt_of_top _ _ _ Nat.lt_log2_self hfs_lt (Nat.testBit_log2 ha0) hfs_top
      -- the invariant through one step
      have hstep : pmul (q ^^^ (1 <<< (a.log2 - f.log2))) f ^^^ (a ^^^ (f <<< (a.log2 - f.log2))) = pmul q f ^^^ a := by
        rw [pmul_xor_left, pmul_shiftLeft_left, pmul_one_left, xor_mid, Nat.xor_self, Nat.xor_zero]
      by_cases hz : a ^^^ (f <<< (a.log2 - f.log2)) = 0
      · rw [hz, pdivmodGo_zero]
        refine ⟨?_, Nat.two_pow_pos _⟩
        show pmul (q ^^^ (1 <<< (a.log2 - f.log2))) f ^^^ 0 = pmul q f ^^^ a
        rw [← hz]
        exact hstep
      · have hlog : (a ^^^ (f <<< (a.log2 - f.log2))).log2 < fuel :=
          Nat.lt_of_lt_of_le ((Nat.log2_lt hz).mpr ha') (Nat.le_of_lt_succ h)
        obtain ⟨h1, h2⟩ := ih _ _ hlog
        rw [h1, hstep]
        exact ⟨rfl, h2⟩

/-- **Division with remainder in GF(2)[x].** a = q·f ⊕ r with r below 2^deg f. -/
theorem pdivmod_spec (a f : Nat) (hf : f ≠ 0) : pmul (pquot a f) f ^^^ prem a f = a ∧ prem a f < 2 ^ f.log2 := by
  have h := pdivmodGo_spec f hf (a + 1) a 0 (Nat.lt_succ_of_le (Nat.log2_le_self a))
  rw [pmul_zero_left, Nat.zero_xor] at h
  exact h

/-- **The remainder is unique.** -/
theorem prem_unique (f : Nat) (hf : f ≠ 0) (q r q' r' : Nat) (hr : r < 2 ^ f.log2) (hr' : r' < 2 ^ f.log2)
    (h : pmul q f ^^^ r = pmul q' f ^^^ r') : r = r' ∧ q = q' := by
  have e : pmul (q ^^^ q') f = r ^^^ r' := by rw [pmul_xor_left]; exact xor_swap _ _ _ _ h
  have hqq : q ^^^ q' = 0 := by
    by_cases hne : q ^^^ q' = 0
    · exact hne
    · have hlt : pmul (q ^^^ q') f < 2 ^ f.log2 := by rw [e]; exact Nat.xor_lt_two_pow hr hr'
      exact absurd hlt (pmul_not_lt _ f hne hf)
  have hq : q = q' := xor_cancel _ _ hqq
  refine ⟨?_, hq⟩
  rw [hqq, pmul_zero_left] at e
  exact xor_cancel _ _ e.symm

theorem prem_eq (a f : Nat) (hf : f ≠ 0) (q r : Nat) (hr : r < 2 ^ f.log2) (h : pmul q f ^^^ r = a) : prem a f = r := by
  obtain ⟨hs, hlt⟩ := pdivmod_spec a f hf
  exact (prem_unique f hf _ _ _ _ hlt hr (hs.trans h.symm)).1

theorem prem_lt (a f : Nat) (hf : f ≠ 0) : prem a f < 2 ^ f.log2 := (pdivmod_spec a f hf).2

theorem prem_of_lt (a f : Nat) (hf : f ≠ 0) (ha : a < 2 ^ f.log2) : prem a f = a :=
  prem_eq a f hf 0 a ha (by rw [pmul_zero_left, Nat.zero_xor])

theorem prem_xor (a b f : Nat) (hf : f ≠ 0) : prem (a ^^^ b) f = prem a f ^^^ prem b f := by
  obtain ⟨ha, hra⟩ := pdivmod_spec a f hf
  obtain ⟨hb, hrb⟩ := pdivmod_spec b f hf
  apply prem_eq _ f hf (pquot a f ^^^ pquot b f) _ (Nat.xor_lt_two_pow hra hrb)
  rw [pmul_xor_left, xor_mid, ha, hb]

/-- Reducing a factor first does not change the remainder of the product. -/
theorem prem_pmul_left (a c f : Nat) (hf : f ≠ 0) : prem (pmul (prem a f) c) f = prem (pmul a c) f := by
  obtain ⟨ha, _⟩ := pdivmod_spec a f hf
  obtain ⟨hp, hrp⟩ := pdivmod_spec (pmul (prem a f) c) f hf
  symm
  apply prem_eq _ f hf (pmul (pquot a f) c ^^^ pquot (pmul (prem a f) c) f) _ hrp
  rw [pmul_xor_left, Nat.xor_assoc, hp, pmul_assoc, pmul_comm c f, ← pmul_assoc, ← pmul_xor_left, ha]

theorem prem_pmul_right (a c f : Nat) (hf : f ≠ 0) : prem (pmul a (prem c f)) f = prem (pmul a c) f := by
  rw [pmul_comm a, prem_pmul_left _ _ _ hf, pmul_comm]

/-! ### The quotient ring -/

/-- Multiplication modulo f: the product reduced. -/
def pmulmod (f a b : Nat) : Nat := prem (pmul a b) f

theorem pmulmod_lt (f a b : Nat) (hf : f ≠ 0) : pmulmod f a b < 2 ^ f.log2 := prem_lt _ f hf

theorem pmulmod_comm (f a b : Nat) : pmulmod f a b = pmulmod f b a := by
  unfold pmulmod; rw [pmul_comm]

theorem pmulmod_assoc (f a b c : Nat) (hf : f ≠ 0) : pmulmod f (pmulmod f a b) c = pmulmod f a (pmulmod f b c) := by
  unfold pmulmod
  rw [prem_pmul_left _ _ _ hf, prem_pmul_right _ _ _ hf, pmul_assoc]

theorem pmulmod_one (f a : Nat) (hf : f ≠ 0) (ha : a < 2 ^ f.log2) : pmulmod f 1 a = a := by
  unfold pmulmod; rw [pmul_one_left]; exact prem_of_lt a f hf ha

theorem pmulmod_xor (f a b c : Nat) (hf : f ≠ 0) : pmulmod f a (b ^^^ c) = pmulmod f a b ^^^ pmulmod f a c := by
  unfold pmulmod; rw [pmul_xor_right, prem_xor _ _ _ hf]

/-! ### Gcm.lean's shift-and-reduce loop is this product -/

theorem log2_ne_zero_of_eq (f : Nat) (hf : f.log2 = 128) : f ≠ 0 := by
  intro h0; rw [h0, Nat.log2_zero] at hf; exact absurd hf (by decide)

/-- Multiplying by x: the shift, reduced once if x^128 appeared. -/
theorem xtimes_eq (f a : Nat) (hf : f.log2 = 128) (ha : a < 2 ^ 128) : xtimes f a = prem (a <<< 1) f := by
  have hf0 : f ≠ 0 := log2_ne_zero_of_eq f hf
  have ha1 : a <<< 1 < 2 ^ 129 := by
    rw [Nat.shiftLeft_eq, Nat.pow_one]
    calc a * 2 < 2 ^ 128 * 2 := Nat.mul_lt_mul_of_pos_right ha (by decide)
      _ = 2 ^ 129 := rfl
  have hdiv : (a <<< 1) >>> 128 = (a <<< 1) / 2 ^ 128 := Nat.shiftRight_eq_div_pow _ _
  have hf129 : f < 2 ^ 129 := by have h := @Nat.lt_log2_self f; rw [hf] at h; exact h
  have hftop : f.testBit 128 = true := by have h := Nat.testBit_log2 hf0; rw [hf] at h; exact h
  show (if (a <<< 1) >>> 128 = 1 then a <<< 1 ^^^ f else a <<< 1) = prem (a <<< 1) f
  by_cases h : (a <<< 1) >>> 128 = 1
  · rw [ite_eq_left h]
    symm
    refine prem_eq _ f hf0 1 _ ?hr ?heq
    case hr =>
      rw [hf]
      apply xor_lt_of_top _ _ 128 ha1 hf129 _ hftop
      rw [Nat.testBit_eq_decide_div_mod_eq, ← hdiv, h]
      decide
    case heq =>
      rw [pmul_one_left, Nat.xor_comm (a <<< 1) f, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [ite_eq_right h]
    symm
    apply prem_of_lt _ f hf0
    rw [hf]
    rw [hdiv] at h
    have hd : (a <<< 1) / 2 ^ 128 < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128), Nat.mul_comm, ← Nat.pow_succ]
      exact ha1
    have hd0 : (a <<< 1) / 2 ^ 128 = 0 := by omega
    have hdm := Nat.div_add_mod (a <<< 1) (2 ^ 128)
    rw [hd0, Nat.mul_zero, Nat.zero_add] at hdm
    rw [← hdm]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The low bits of b, one bit at a time: b mod 2^(n+1) is b's bit 0 with (b >> 1) mod 2^n shifted up. -/
theorem mod_two_pow_succ_xor (b n : Nat) : b % 2 ^ (n + 1) = b % 2 ^^^ ((b >>> 1) % 2 ^ n) <<< 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i => simp [Nat.testBit_succ, Nat.add_comm]

/-- The loop's invariant: acc accumulates the product of the bits of b consumed so far with a, reduced. -/
theorem mulmodGo_spec (f : Nat) (hf : f.log2 = 128) :
    ∀ (n a b acc : Nat), a < 2 ^ 128 → mulmodGo f a b n acc = acc ^^^ prem (pmul (b % 2 ^ n) a) f := by
  have hf0 : f ≠ 0 := log2_ne_zero_of_eq f hf
  intro n
  induction n with
  | zero =>
    intro a b acc _
    show acc = acc ^^^ prem (pmul (b % 2 ^ 0) a) f
    rw [Nat.pow_zero, Nat.mod_one, pmul_zero_left, prem_of_lt 0 f hf0 (Nat.two_pow_pos _), Nat.xor_zero]
  | succ n ih =>
    intro a b acc ha
    show mulmodGo f (xtimes f a) (b >>> 1) n (if b &&& 1 = 1 then acc ^^^ a else acc)
      = acc ^^^ prem (pmul (b % 2 ^ (n + 1)) a) f
    have hxa : xtimes f a < 2 ^ 128 := by rw [xtimes_eq f a hf ha, ← hf]; exact prem_lt _ f hf0
    rw [ih (xtimes f a) (b >>> 1) _ hxa, xtimes_eq f a hf ha, prem_pmul_right _ _ _ hf0, pmul_shiftLeft_right,
      ← pmul_shiftLeft_left, mod_two_pow_succ_xor b n, pmul_xor_left, prem_xor _ _ _ hf0, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · rw [h0, ite_eq_right (by decide), pmul_zero_left, prem_of_lt 0 f hf0 (Nat.two_pow_pos _), Nat.zero_xor]
    · rw [h1, ite_eq_left rfl, pmul_one_left, prem_of_lt a f hf0 (by rw [hf]; exact ha), Nat.xor_assoc]

/-- **Gcm.lean's `mulmod` is multiplication in GF(2)[x]/(f)** for f of degree 128, on numbers below 2^128. -/
theorem mulmod_eq_pmulmod (f a b : Nat) (hf : f.log2 = 128) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    mulmod f a b = pmulmod f a b := by
  unfold mulmod
  rw [mulmodGo_spec f hf 128 a b 0 ha, Nat.mod_eq_of_lt hb, Nat.zero_xor, pmulmod_comm]
  rfl

theorem gcmPoly_log2 : gcmPoly.log2 = 128 := by decide +kernel

theorem gcmPoly_ne_zero : gcmPoly ≠ 0 := log2_ne_zero_of_eq _ gcmPoly_log2

/-- **GF(2^128)'s arithmetic as the code computes it is a commutative ring** on the numbers below 2^128: closed,
associative, commutative, distributive over XOR, with 1 as its unit. The inverse of every nonzero element (stage 3) is
what is left for a field. -/
theorem mulmod_gcm_lt (a b : Nat) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) : mulmod gcmPoly a b < 2 ^ 128 := by
  rw [mulmod_eq_pmulmod _ _ _ gcmPoly_log2 ha hb, ← gcmPoly_log2]
  exact pmulmod_lt _ _ _ gcmPoly_ne_zero

theorem mulmod_gcm_comm (a b : Nat) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) : mulmod gcmPoly a b = mulmod gcmPoly b a := by
  rw [mulmod_eq_pmulmod _ _ _ gcmPoly_log2 ha hb, mulmod_eq_pmulmod _ _ _ gcmPoly_log2 hb ha, pmulmod_comm]

theorem mulmod_gcm_assoc (a b c : Nat) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (hc : c < 2 ^ 128) :
    mulmod gcmPoly (mulmod gcmPoly a b) c = mulmod gcmPoly a (mulmod gcmPoly b c) := by
  rw [mulmod_eq_pmulmod _ _ _ gcmPoly_log2 (mulmod_gcm_lt a b ha hb) hc, mulmod_eq_pmulmod _ _ _ gcmPoly_log2 ha hb,
    mulmod_eq_pmulmod _ _ _ gcmPoly_log2 ha (mulmod_gcm_lt b c hb hc), mulmod_eq_pmulmod _ _ _ gcmPoly_log2 hb hc]
  exact pmulmod_assoc _ _ _ _ gcmPoly_ne_zero

theorem mulmod_gcm_one (a : Nat) (ha : a < 2 ^ 128) : mulmod gcmPoly 1 a = a := by
  rw [mulmod_eq_pmulmod _ _ _ gcmPoly_log2 (by decide) ha]
  exact pmulmod_one _ _ gcmPoly_ne_zero (gcmPoly_log2 ▸ ha)

theorem mulmod_gcm_xor (a b c : Nat) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (hc : c < 2 ^ 128) :
    mulmod gcmPoly a (b ^^^ c) = mulmod gcmPoly a b ^^^ mulmod gcmPoly a c := by
  rw [mulmod_eq_pmulmod _ _ _ gcmPoly_log2 ha (Nat.xor_lt_two_pow hb hc), mulmod_eq_pmulmod _ _ _ gcmPoly_log2 ha hb,
    mulmod_eq_pmulmod _ _ _ gcmPoly_log2 ha hc]
  exact pmulmod_xor _ _ _ _ gcmPoly_ne_zero

/-- Spot checks the kernel computes: x^7 mod (x^3 + x + 1) = 1 as Gcm.lean's `pmod` has it, and the reduced product
agrees with the loop on the examples beside `mulmod`. -/
example : prem 128 11 = 1 := by decide +kernel
example : pmulmod gcmPoly 2 (1 <<< 127) = 135 := by decide +kernel
example : pmulmod gcmPoly 3 3 = 5 := by decide +kernel

end
end Irl
