module

/-
GF(2^128) as a field in Lean, stage 3: inverses by Bézout, under irreducibility (docs/formal.md section 26; claims
ledger C28).

Stage 2 made the numbers below 2^deg f a commutative ring under XOR and `pmulmod f`. A field needs one more thing: an
inverse for every nonzero element. Here it is the extended Euclidean algorithm in GF(2)[x] (`egcd`), which returns
d, u, v with u·f ⊕ v·x = d and d dividing both f and x (`egcd_spec`). When f is irreducible — not 0 or 1, and
factoring only trivially (`Irreducible`; 1 is GF(2)[x]'s only unit) — d divides f, so d is 1 or f; d = f is impossible
for a nonzero x below 2^deg f, since a nonzero multiple of f has its top bit at or past deg f. So d = 1, and v reduced
is x's inverse: `pmulmod_inv`. For GCM's polynomial, `mulmod_gcm_inv`: mulmod gcmPoly x (pinv gcmPoly x) = 1.

The irreducibility of gcmPoly is a hypothesis of these theorems, not a theorem here: Irl/BenOr.lean proves it
(`gcm_poly_irreducible`, ledger C17) and discharges it (`mulmod_gcm_inv_of_ne_zero`). Everything that rests on the field
— the `SimpleField` instance, and the join of the generic theorems to the loops — carries it as the class
`GcmIrreducible` (Irl/GF128.lean), which Irl/BenOr.lean makes an instance. The kernel does compute an inverse, though:
`pinv gcmPoly 2` times 2 is 1 in the examples at the end, with every step of Euclid's algorithm run by the kernel.
-/
public import Irl.Gf2Mod

namespace Irl

@[expose] public section

/-- g divides a in GF(2)[x]. -/
def PDvd (g a : Nat) : Prop := ∃ h, pmul g h = a

/-- Irreducible over GF(2): not 0 or 1, and no factorization but the trivial ones (1 is the only unit). -/
def Irreducible (f : Nat) : Prop := 1 < f ∧ ∀ g h, pmul g h = f → g = 1 ∨ h = 1

theorem pdvd_refl (a : Nat) : PDvd a a := ⟨1, pmul_one_right a⟩

theorem pdvd_zero (a : Nat) : PDvd a 0 := ⟨0, pmul_zero_right a⟩

theorem pdvd_xor (d a b : Nat) (ha : PDvd d a) (hb : PDvd d b) : PDvd d (a ^^^ b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨x ^^^ y, by rw [pmul_xor_right, hx, hy]⟩

theorem pdvd_pmul (d b q : Nat) (hb : PDvd d b) : PDvd d (pmul q b) := by
  obtain ⟨h, hh⟩ := hb
  exact ⟨pmul q h, by rw [← hh, pmul_comm q (pmul d h), pmul_assoc, pmul_comm h q]⟩

theorem xor4 (a b c : Nat) : (a ^^^ b) ^^^ (c ^^^ a) = b ^^^ c := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

/-! ### The extended Euclidean algorithm -/

/-- egcdGo fuel a b = (d, u, v) with u·a ⊕ v·b = d; the fuel bounds the recursion (b's own size is enough). -/
def egcdGo : Nat → Nat → Nat → Nat × Nat × Nat
  | 0, a, _ => (a, 1, 0)
  | fuel + 1, a, b =>
    if b = 0 then (a, 1, 0)
    else
      let t := egcdGo fuel b (prem a b)
      (t.1, t.2.2, t.2.1 ^^^ pmul (pquot a b) t.2.2)

def egcd (a b : Nat) : Nat × Nat × Nat := egcdGo (b + 1) a b

theorem egcdGo_succ (fuel a b : Nat) :
    egcdGo (fuel + 1) a b = if b = 0 then (a, 1, 0)
      else ((egcdGo fuel b (prem a b)).1, (egcdGo fuel b (prem a b)).2.2,
        (egcdGo fuel b (prem a b)).2.1 ^^^ pmul (pquot a b) (egcdGo fuel b (prem a b)).2.2) := rfl

/-- **Bézout in GF(2)[x].** u·a ⊕ v·b = d, and d divides a and b. -/
theorem egcdGo_spec : ∀ (fuel a b : Nat), b < fuel →
    pmul (egcdGo fuel a b).2.1 a ^^^ pmul (egcdGo fuel a b).2.2 b = (egcdGo fuel a b).1 ∧
      PDvd (egcdGo fuel a b).1 a ∧ PDvd (egcdGo fuel a b).1 b := by
  intro fuel
  induction fuel with
  | zero => intro a b h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro a b h
    rw [egcdGo_succ]
    by_cases hb : b = 0
    · rw [ite_eq_left hb]
      subst hb
      refine ⟨?_, pdvd_refl a, pdvd_zero a⟩
      show pmul 1 a ^^^ pmul 0 0 = a
      rw [pmul_one_left, pmul_zero_left, Nat.xor_zero]
    · rw [ite_eq_right hb]
      have hr : prem a b < fuel :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (prem_lt a b hb) (Nat.log2_self_le hb)) (Nat.le_of_lt_succ h)
      obtain ⟨h1, hdb, hdr⟩ := ih b (prem a b) hr
      obtain ⟨hab, _⟩ := pdivmod_spec a b hb
      show pmul (egcdGo fuel b (prem a b)).2.2 a ^^^
          pmul ((egcdGo fuel b (prem a b)).2.1 ^^^ pmul (pquot a b) (egcdGo fuel b (prem a b)).2.2) b
          = (egcdGo fuel b (prem a b)).1 ∧
        PDvd (egcdGo fuel b (prem a b)).1 a ∧ PDvd (egcdGo fuel b (prem a b)).1 b
      generalize egcdGo fuel b (prem a b) = t at h1 hdb hdr ⊢
      generalize prem a b = r at h1 hdr hab ⊢
      generalize pquot a b = q at hab ⊢
      refine ⟨?_, ?_, hdb⟩
      · rw [← hab, pmul_xor_right, pmul_xor_left, pmul_comm q t.2.2, pmul_assoc, xor4, Nat.xor_comm]
        exact h1
      · rw [← hab]
        exact pdvd_xor _ _ _ (pdvd_pmul _ _ _ hdb) hdr

theorem egcd_spec (a b : Nat) :
    pmul (egcd a b).2.1 a ^^^ pmul (egcd a b).2.2 b = (egcd a b).1 ∧ PDvd (egcd a b).1 a ∧ PDvd (egcd a b).1 b :=
  egcdGo_spec (b + 1) a b (Nat.lt_succ_self b)

/-! ### The inverse -/

/-- The inverse of x modulo f: x's Bézout coefficient, reduced. -/
def pinv (f x : Nat) : Nat := prem (egcd f x).2.2 f

theorem pinv_lt (f x : Nat) (hf : f ≠ 0) : pinv f x < 2 ^ f.log2 := prem_lt _ f hf

theorem irreducible_ne_zero (f : Nat) (h : Irreducible f) : f ≠ 0 := by
  intro h0
  rw [h0] at h
  exact absurd h.1 (by decide)

theorem irreducible_one_lt_pow (f : Nat) (h : Irreducible f) : 1 < 2 ^ f.log2 := by
  have hf0 : f ≠ 0 := irreducible_ne_zero f h
  have hlog : 1 ≤ f.log2 := by
    by_cases hl : f.log2 < 1
    · exact absurd ((Nat.log2_lt hf0).mp hl) (by have := h.1; omega)
    · omega
  exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hlog)

/-- **Every nonzero element has an inverse** when f is irreducible: x · pinv f x ≡ 1 (mod f). -/
theorem pmulmod_inv (f x : Nat) (hirr : Irreducible f) (hx0 : x ≠ 0) (hx : x < 2 ^ f.log2) :
    pmulmod f x (pinv f x) = 1 := by
  have hf0 : f ≠ 0 := irreducible_ne_zero f hirr
  obtain ⟨hbez, hdf, hdx⟩ := egcd_spec f x
  obtain ⟨h, hh⟩ := hdf
  have hd1 : (egcd f x).1 = 1 := by
    rcases hirr.2 _ _ hh with hd | hh1
    · exact hd
    · exfalso
      rw [hh1, pmul_one_right] at hh
      obtain ⟨y, hy⟩ := hdx
      rw [hh] at hy
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, pmul_zero_right] at hy
        exact hx0 hy.symm
      exact pmul_not_lt y f hy0 hf0 (by rw [pmul_comm, hy]; exact hx)
  rw [hd1] at hbez
  have hvx : pmul (egcd f x).2.2 x = 1 ^^^ pmul (egcd f x).2.1 f := by
    have e := congrArg (fun z => z ^^^ pmul (egcd f x).2.1 f) hbez
    rw [Nat.xor_comm (pmul _ f) (pmul _ x), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at e
    exact e
  have hpf : prem (pmul (egcd f x).2.1 f) f = 0 :=
    prem_eq _ f hf0 (egcd f x).2.1 0 (Nat.two_pow_pos _) (Nat.xor_zero _)
  unfold pmulmod pinv
  rw [prem_pmul_right _ _ _ hf0, pmul_comm, hvx, prem_xor _ _ _ hf0, prem_of_lt 1 f hf0 (irreducible_one_lt_pow f hirr),
    hpf, Nat.xor_zero]

theorem pinv_gcm_lt (x : Nat) : pinv gcmPoly x < 2 ^ 128 := by
  rw [← gcmPoly_log2]; exact pinv_lt _ _ gcmPoly_ne_zero

/-- **GF(2^128)'s inverse as the code can compute it**, under gcmPoly's irreducibility: x · pinv gcmPoly x = 1 for
every nonzero x below 2^128, with `mulmod` the shift-and-reduce loop. -/
theorem mulmod_gcm_inv (hirr : Irreducible gcmPoly) (x : Nat) (hx0 : x ≠ 0) (hx : x < 2 ^ 128) :
    mulmod gcmPoly x (pinv gcmPoly x) = 1 := by
  rw [mulmod_eq_pmulmod _ _ _ gcmPoly_log2 hx (pinv_gcm_lt x)]
  exact pmulmod_inv _ _ hirr hx0 (by rw [gcmPoly_log2]; exact hx)

/-- The kernel runs Euclid's algorithm on GCM's polynomial: the inverses of x and of x + 1, checked by the loop. -/
example : mulmod gcmPoly 2 (pinv gcmPoly 2) = 1 := by decide +kernel
example : mulmod gcmPoly 3 (pinv gcmPoly 3) = 1 := by decide +kernel

end
end Irl
