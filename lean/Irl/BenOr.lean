module

/-
GCM's polynomial is irreducible, kernel-checked: IRL-002 (docs/open-problems.md#irl-002; docs/formal.md section 28;
claims ledger C17).

Gcm.lean computed Rabin's test on x^128 + x^7 + x^2 + x + 1 and cited the criterion that makes the test a proof. Here
the proof is whole, by Ben-Or's test (M. Ben-Or, "Probabilistic algorithms in finite fields", FOCS 1981): a polynomial f
of degree 128 is irreducible if gcd(f, x^(2^d) + x) = 1 for every d from 1 to 64. Why: if f = a · b with neither factor
1, the degrees of a and b add up to 128 (log2_pmul), so one of them has degree at most 64, and that one has an
irreducible factor q of some degree d from 1 to 64 (exists_irreducible_factor). By IRL-001 (Fermat.lean), q divides
x^(2^d) + x; it divides f too, so it divides gcd(f, x^(2^d) + x), which is 1; and only 1 divides 1, which q is not.

The 64 gcds are the kernel's: `benOrGo` squares x modulo f with the code's own loop (Gcm.lean's mulmod, each square
carried to the next, so 64 multiplications in all) and runs Euclid's algorithm (Gf2Inv.lean's egcd) on f and each
x^(2^d) + x; `decide +kernel` evaluates it, and `egcd_spec` turns each gcd of 1 into the Bézout identity the proof
divides into. The same test says no for two reducible polynomials of degree 128, so it isn't one that always passes.

With the polynomial irreducible, `GcmIrreducible` (GF128.lean) is an instance rather than a hypothesis: GF(2^128) as
the code computes it is a `SimpleField`, every nonzero element has an inverse, and the MAC's bound on byte messages
holds for the code's own field with nothing assumed.
-/
public import Irl.Fermat
public import Irl.GF128

namespace Irl

@[expose] public section

-- Unfolding the 128-step multiplication loop is never what an elaboration step wants; the kernel still runs it.
attribute [local irreducible] mulmod mulmodGo xtimes

/-! ### Degrees and divisibility -/

theorem le_log2_of_testBit {n i : Nat} (h : n.testBit i = true) : i ≤ n.log2 := by
  have hn : n ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_testBit] at h
    exact Bool.false_ne_true h
  exact (Nat.le_log2 hn).mpr (Nat.ge_two_pow_of_testBit h)

/-- The degree of a product is the sum of the degrees. -/
theorem log2_pmul (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) : (pmul a b).log2 = a.log2 + b.log2 := by
  have htop := pmul_testBit_top a b ha hb
  have hne : pmul a b ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_testBit] at htop
    exact Bool.false_ne_true htop
  have hlt := (Nat.log2_lt hne).mpr (pmul_lt a b)
  have hge := le_log2_of_testBit htop
  omega

theorem pdvd_trans {a b c : Nat} (hab : PDvd a b) (hbc : PDvd b c) : PDvd a c := by
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hbc
  exact ⟨pmul x y, by rw [← pmul_assoc, hx, hy]⟩

/-- A zero remainder is a divisor. -/
theorem pdvd_of_prem (a f : Nat) (hf : f ≠ 0) (h : prem a f = 0) : PDvd f a := by
  have e := (pdivmod_spec a f hf).1
  rw [h, Nat.xor_zero, pmul_comm] at e
  exact ⟨pquot a f, e⟩

/-- f divides a minus its remainder. -/
theorem pdvd_xor_prem (a f : Nat) (hf : f ≠ 0) : PDvd f (a ^^^ prem a f) := by
  have e := congrArg (fun z => z ^^^ prem a f) (pdivmod_spec a f hf).1
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, pmul_comm] at e
  exact ⟨pquot a f, e⟩

/-- Only 1 divides 1 (1 is GF(2)[x]'s only unit). -/
theorem eq_one_of_pdvd_one (q : Nat) (h : PDvd q 1) : q = 1 := by
  obtain ⟨c, hc⟩ := h
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, pmul_zero_left] at hc
    exact Nat.zero_ne_one hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, pmul_zero_right] at hc
    exact Nat.zero_ne_one hc
  have hdeg := log2_pmul q c hq0 hc0
  rw [hc] at hdeg
  have h1 : (1 : Nat).log2 = 0 := by decide
  have hq2 : q < 2 ^ 1 := (Nat.log2_lt hq0).mp (by omega)
  rw [Nat.pow_one] at hq2
  omega

theorem exists_irreducible_factor_aux : ∀ n g : Nat, g < n → 1 < g →
    ∃ q, Irreducible q ∧ PDvd q g ∧ q.log2 ≤ g.log2
  | 0, g, hgn, _ => absurd hgn (Nat.not_lt_zero g)
  | n + 1, g, hgn, hg => by
    by_cases hirr : Irreducible g
    · exact ⟨g, hirr, pdvd_refl g, Nat.le_refl _⟩
    · have hfac : ∃ a b, pmul a b = g ∧ a ≠ 1 ∧ b ≠ 1 := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨hg, fun a b hab => ?_⟩
        by_cases ha : a = 1
        · exact Or.inl ha
        · exact Or.inr (Classical.byContradiction fun hb => hno ⟨a, b, hab, ha, hb⟩)
      obtain ⟨a, b, hab, ha1, hb1⟩ := hfac
      have hg0 : g ≠ 0 := by omega
      have ha0 : a ≠ 0 := by
        intro h
        rw [h, pmul_zero_left] at hab
        exact hg0 hab.symm
      have hb0 : b ≠ 0 := by
        intro h
        rw [h, pmul_zero_right] at hab
        exact hg0 hab.symm
      have hdeg := log2_pmul a b ha0 hb0
      rw [hab] at hdeg
      have hb2 : 1 ≤ b.log2 := by
        apply Classical.byContradiction
        intro hlt
        have hb2' : b < 2 ^ 1 := (Nat.log2_lt hb0).mp (by omega)
        rw [Nat.pow_one] at hb2'
        omega
      have halt : a < g := by
        have h1 : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
        have h2 : 2 ^ (a.log2 + 1) ≤ 2 ^ g.log2 := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ g.log2 ≤ g := Nat.log2_self_le hg0
        omega
      obtain ⟨q, hq, hqa, hqdeg⟩ := exists_irreducible_factor_aux n a (by omega) (by omega)
      exact ⟨q, hq, pdvd_trans hqa ⟨b, hab⟩, by omega⟩

/-- Every polynomial of degree at least 1 has an irreducible factor, of degree no more than its own. -/
theorem exists_irreducible_factor (g : Nat) (hg : 1 < g) : ∃ q, Irreducible q ∧ PDvd q g ∧ q.log2 ≤ g.log2 :=
  exists_irreducible_factor_aux (g + 1) g (Nat.lt_succ_self g) hg

/-! ### Ben-Or's test, computed -/

/-- From a = x^(2^j) mod f: k more squarings, and after each, whether gcd(f, x^(2^d) + x) = 1 (`^^^ 2` adds x). -/
def benOrGo (f : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | a, k + 1 =>
    let s := mulmod f a a
    (egcd f (s ^^^ 2)).1 == 1 && benOrGo f s k

/-- Ben-Or's test for a polynomial of degree 128: gcd(f, x^(2^d) + x) = 1 for d = 1 to 64. -/
def benOr128 (f : Nat) : Bool := benOrGo f 2 64

theorem benOrGo_spec (f : Nat) : ∀ (k a : Nat), benOrGo f a k = true →
    ∀ j, j < k → (egcd f (frob f a (j + 1) ^^^ 2)).1 = 1
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, a, h, j, hj => by
    have h' : ((egcd f (mulmod f a a ^^^ 2)).1 == 1 && benOrGo f (mulmod f a a) k) = true := h
    rw [Bool.and_eq_true_iff] at h'
    cases j with
    | zero => exact beq_iff_eq.mp h'.1
    | succ j => exact benOrGo_spec f k (mulmod f a a) h'.2 j (by omega)

/-- **The 64 gcds**, run by the kernel: gcd(gcmPoly, x^(2^d) + x) = 1 for every d from 1 to 64. -/
theorem gcm_benor_test : benOr128 gcmPoly = true := by decide +kernel

/-- The test says no where it should: x^128 + x^2 + 1 = (x^64 + x + 1)^2 and x^128 + 1 = (x + 1)^128. -/
example : benOr128 ((1 <<< 128) ||| 5) = false := by decide +kernel
example : benOr128 ((1 <<< 128) ||| 1) = false := by decide +kernel

/-! ### The squaring loop computes x^(2^d) mod gcmPoly -/

theorem frob_gcm_eq_prem : ∀ (k a m : Nat), a < 2 ^ 128 → prem (1 <<< m) gcmPoly = a →
    frob gcmPoly a k = prem (1 <<< (m * 2 ^ k)) gcmPoly
  | 0, a, m, _, h => by
    rw [Nat.pow_zero, Nat.mul_one, h]
    rfl
  | k + 1, a, m, ha, h => by
    have hsq : prem (1 <<< (2 * m)) gcmPoly = mulmod gcmPoly a a := by
      rw [mulmod_eq_pmulmod _ _ _ gcmPoly_log2 ha ha]
      unfold pmulmod
      rw [← h, prem_pmul_left _ _ _ gcmPoly_ne_zero, prem_pmul_right _ _ _ gcmPoly_ne_zero,
        pmul_shiftLeft_left, pmul_one_left, ← Nat.shiftLeft_add, Nat.two_mul]
    show frob gcmPoly (mulmod gcmPoly a a) k = _
    rw [frob_gcm_eq_prem k (mulmod gcmPoly a a) (2 * m) (mulmod_gcm_lt a a ha ha) hsq, Nat.pow_succ,
      Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm m 2]

theorem prem_x_gcm : prem (1 <<< 1) gcmPoly = 2 :=
  prem_of_lt _ _ gcmPoly_ne_zero (by rw [gcmPoly_log2]; decide)

/-! ### The theorem -/

/-- **IRL-002: GCM's polynomial x^128 + x^7 + x^2 + x + 1 is irreducible over GF(2).** -/
theorem gcm_poly_irreducible : Irreducible gcmPoly := by
  have hf0 := gcmPoly_ne_zero
  have hcert := benOrGo_spec gcmPoly 64 2 gcm_benor_test
  -- No irreducible factor of degree 1 to 64 divides gcmPoly.
  have hnone : ∀ q, Irreducible q → PDvd q gcmPoly → q.log2 ≤ 64 → False := by
    intro q hq hqf hqdeg
    have hq0 := irreducible_ne_zero q hq
    have hd1 : 1 ≤ q.log2 := by
      have hlt := irreducible_one_lt_pow q hq
      apply Classical.byContradiction
      intro h
      have h0 : q.log2 = 0 := by omega
      rw [h0] at hlt
      exact absurd hlt (by decide)
    have hg := hcert (q.log2 - 1) (by omega)
    rw [Nat.sub_add_cancel hd1] at hg
    have hfrob : frob gcmPoly 2 q.log2 = prem (1 <<< (2 ^ q.log2)) gcmPoly := by
      rw [frob_gcm_eq_prem q.log2 2 1 (by decide) prem_x_gcm, Nat.one_mul]
    -- q divides x^(2^d) + x (IRL-001) and x^(2^d) + (x^(2^d) mod gcmPoly), so it divides their sum.
    have hq1 : PDvd q ((1 <<< (2 ^ q.log2)) ^^^ 2) := pdvd_of_prem _ q hq0 (x_pow_two_pow_dvd q hq)
    have hq2 : PDvd q ((1 <<< (2 ^ q.log2)) ^^^ frob gcmPoly 2 q.log2) := by
      rw [hfrob]
      exact pdvd_trans hqf (pdvd_xor_prem _ gcmPoly hf0)
    have hsum : ((1 <<< (2 ^ q.log2)) ^^^ 2) ^^^ ((1 <<< (2 ^ q.log2)) ^^^ frob gcmPoly 2 q.log2) =
        frob gcmPoly 2 q.log2 ^^^ 2 := by
      rw [xor_mid, Nat.xor_self, Nat.zero_xor, Nat.xor_comm]
    have hq3 : PDvd q (frob gcmPoly 2 q.log2 ^^^ 2) := by
      have h3 := pdvd_xor _ _ _ hq1 hq2
      rw [hsum] at h3
      exact h3
    -- The Bézout identity for gcd(gcmPoly, x^(2^d) + x) = 1 then puts q under 1.
    obtain ⟨hbez, -, -⟩ := egcd_spec gcmPoly (frob gcmPoly 2 q.log2 ^^^ 2)
    rw [hg] at hbez
    have hq1' : PDvd q 1 := by
      rw [← hbez]
      exact pdvd_xor _ _ _ (pdvd_pmul _ _ _ hqf) (pdvd_pmul _ _ _ hq3)
    have := eq_one_of_pdvd_one q hq1'
    have := hq.1
    omega
  refine ⟨by decide, fun a b hab => ?_⟩
  apply Classical.byContradiction
  intro hno
  have ha1 : a ≠ 1 := fun h => hno (Or.inl h)
  have hb1 : b ≠ 1 := fun h => hno (Or.inr h)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, pmul_zero_left] at hab
    exact hf0 hab.symm
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, pmul_zero_right] at hab
    exact hf0 hab.symm
  have hdeg := log2_pmul a b ha0 hb0
  rw [hab, gcmPoly_log2] at hdeg
  by_cases hle : a.log2 ≤ 64
  · obtain ⟨q, hq, hqa, hqdeg⟩ := exists_irreducible_factor a (by omega)
    exact hnone q hq (pdvd_trans hqa ⟨b, hab⟩) (by omega)
  · obtain ⟨q, hq, hqb, hqdeg⟩ := exists_irreducible_factor b (by omega)
    exact hnone q hq (pdvd_trans hqb ⟨a, by rw [pmul_comm]; exact hab⟩) (by omega)

/-! ### What it unlocks -/

/-- GCM's polynomial is irreducible, so GF128.lean's field needs no hypothesis. -/
instance gcmIrreducible : GcmIrreducible := ⟨gcm_poly_irreducible⟩

/-- **Every nonzero element of GF(2^128) has an inverse** under the code's multiplication (IRL-003), nothing assumed. -/
theorem mulmod_gcm_inv_of_ne_zero (x : Nat) (hx0 : x ≠ 0) (hx : x < 2 ^ 128) :
    mulmod gcmPoly x (pinv gcmPoly x) = 1 := by
  exact mulmod_gcm_inv gcm_poly_irreducible x hx0 hx

/-- **The MAC on byte messages, over the code's own GF(2^128), nothing assumed**: with keys and pads uniform over all
2^128 elements and the tag of m seen as t, a forger's (m', t') with m' ≠ m or t' ≠ t is accepted with probability at
most max(L, L′)/2^128, L and L′ the messages' block counts as mac.js splits them. -/
theorem mac_pad_security_gcm (m m' : List Nat) (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256)
    (hl : m.length < 2 ^ 128) (hl' : m'.length < 2 ^ 128) (t t' : GF128) (hdiff : m ≠ m' ∨ t' ≠ t) :
    macPadConditional allGF128 allGF128 (blocksF m) t (blocksF m') t'
      ≤ ((max (blocksOf m).length (blocksOf m').length : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  exact mac_pad_security_bytes m m' hb hb' hl hl' t t' hdiff

/-- **The AMD check, over the code's own GF(2^128), nothing assumed** (F6.5): for an encoding of d blocks, d odd, a
change fixed independently of x (s′ for the message, a for x, c for the tag, not all three unchanged) passes the check
for at most d + 1 of the 2^128 values of x; with x uniform, at most (d + 1)/2^128. The check is shares.js's, on the
numbers (`amdPasses_val`); the uniform x is outside Lean (C18). -/
theorem amd_tamper_security_gcm (d : Nat) (hodd : d % 2 = 1) (s s' : List GF128) (hs : s.length = d)
    (hs' : s'.length = d) (a c : GF128) (hoff : ¬(s' = s ∧ a = 0 ∧ c = 0)) :
    amdTamperProbability allGF128 s s' a c ≤ ((d + 1 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  exact amd_tamper_security_field d hodd s s' hs hs' a c hoff

end
end Irl
