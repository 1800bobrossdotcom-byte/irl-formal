module

/-
Fermat's little theorem in GF(2)[x]/g, and so IRL-001 (docs/open-problems.md#irl-001; docs/formal.md section 28; claims
ledger C17): an irreducible polynomial g of degree d divides x^(2^d) + x.

Gf2Inv.lean gave every nonzero residue modulo an irreducible g an inverse. Here that becomes Fermat by the classical
product argument: multiplying every nonzero residue by a fixed nonzero a only reorders them (one-to-one, because a can
be cancelled; onto, because a has an inverse), so the product of all 2^d − 1 of them equals a^(2^d − 1) times itself,
and that product can be cancelled too. So a^(2^d − 1) = 1, and a^(2^d) = a for every residue a, zero included. With
a = x mod g, and x^(2^d) mod g computed as (x mod g)^(2^d), that is the theorem.

  pmulmod_eq_zero, pmulmod_cancel : no zero divisors, and cancellation, modulo an irreducible g;
  prodmod_perm                    : a product doesn't depend on the order of its factors;
  fermat                          : a^(2^d) = a for every residue a;
  x_pow_two_pow_dvd               : prem (x^(2^d) + x) g = 0, IRL-001's statement word for word.

Nothing here is computed: the theorems are for every irreducible g, and x^(2^d) is a number of 2^d + 1 bits that the
proof never builds. BenOr.lean uses them on GCM's polynomial.
-/
public import Irl.Gf2Inv

namespace Irl

@[expose] public section

/-! ### Arithmetic modulo an irreducible polynomial -/

theorem prem_zero (f : Nat) (hf : f ≠ 0) : prem 0 f = 0 := prem_of_lt 0 f hf (Nat.two_pow_pos _)

theorem pmulmod_zero_left (f b : Nat) (hf : f ≠ 0) : pmulmod f 0 b = 0 := by
  unfold pmulmod; rw [pmul_zero_left, prem_zero f hf]

theorem pmulmod_zero_right (f a : Nat) (hf : f ≠ 0) : pmulmod f a 0 = 0 := by
  unfold pmulmod; rw [pmul_zero_right, prem_zero f hf]

theorem pmulmod_one_right (f a : Nat) (hf : f ≠ 0) (ha : a < 2 ^ f.log2) : pmulmod f a 1 = a := by
  rw [pmulmod_comm]; exact pmulmod_one f a hf ha

/-- No zero divisors modulo an irreducible q. -/
theorem pmulmod_eq_zero (q a b : Nat) (hq : Irreducible q) (ha : a < 2 ^ q.log2) (hb : b < 2 ^ q.log2)
    (h : pmulmod q a b = 0) : a = 0 ∨ b = 0 := by
  have hq0 := irreducible_ne_zero q hq
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · right
    calc b = pmulmod q 1 b := (pmulmod_one q b hq0 hb).symm
      _ = pmulmod q (pmulmod q (pinv q a) a) b := by
          rw [pmulmod_comm q (pinv q a) a, pmulmod_inv q a hq ha0 ha]
      _ = pmulmod q (pinv q a) (pmulmod q a b) := pmulmod_assoc q _ _ _ hq0
      _ = 0 := by rw [h, pmulmod_zero_right q _ hq0]

/-- A nonzero factor cancels modulo an irreducible q. -/
theorem pmulmod_cancel (q a y y' : Nat) (hq : Irreducible q) (ha0 : a ≠ 0) (ha : a < 2 ^ q.log2)
    (hy : y < 2 ^ q.log2) (hy' : y' < 2 ^ q.log2) (h : pmulmod q a y = pmulmod q a y') : y = y' := by
  have hq0 := irreducible_ne_zero q hq
  have hx : pmulmod q a (y ^^^ y') = 0 := by rw [pmulmod_xor q a y y' hq0, h, Nat.xor_self]
  rcases pmulmod_eq_zero q a (y ^^^ y') hq ha (Nat.xor_lt_two_pow hy hy') hx with h0 | h0
  · exact absurd h0 ha0
  · exact xor_cancel y y' h0

/-! ### Products and powers -/

/-- The product of a list modulo q. -/
def prodmod (q : Nat) : List Nat → Nat
  | [] => 1
  | a :: l => pmulmod q a (prodmod q l)

/-- a^k modulo q, by k multiplications. -/
def ppow (q a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => pmulmod q a (ppow q a k)

theorem prodmod_lt (q : Nat) (hq0 : q ≠ 0) (h1 : 1 < 2 ^ q.log2) : ∀ l : List Nat, prodmod q l < 2 ^ q.log2
  | [] => h1
  | _ :: _ => pmulmod_lt q _ _ hq0

theorem ppow_lt (q a : Nat) (hq0 : q ≠ 0) (h1 : 1 < 2 ^ q.log2) : ∀ k, ppow q a k < 2 ^ q.log2
  | 0 => h1
  | _ + 1 => pmulmod_lt q _ _ hq0

/-- The order of the factors doesn't matter. -/
theorem prodmod_perm (q : Nat) (hq0 : q ≠ 0) {l₁ l₂ : List Nat} (h : l₁.Perm l₂) :
    prodmod q l₁ = prodmod q l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [prodmod]; rw [ih]
  | swap x y l =>
    simp only [prodmod]
    rw [← pmulmod_assoc q y x _ hq0, ← pmulmod_assoc q x y _ hq0, pmulmod_comm q y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem mul4 (q a b c d : Nat) (hq0 : q ≠ 0) :
    pmulmod q (pmulmod q a b) (pmulmod q c d) = pmulmod q (pmulmod q a c) (pmulmod q b d) := by
  rw [pmulmod_assoc q a b _ hq0, pmulmod_assoc q a c _ hq0, ← pmulmod_assoc q b c d hq0,
    pmulmod_comm q b c, pmulmod_assoc q c b d hq0]

/-- Multiplying every factor by a multiplies the product by a^(number of factors). -/
theorem prodmod_map (q a : Nat) (hq0 : q ≠ 0) (h1 : 1 < 2 ^ q.log2) : ∀ l : List Nat,
    prodmod q (l.map (pmulmod q a)) = pmulmod q (ppow q a l.length) (prodmod q l)
  | [] => (pmulmod_one q 1 hq0 h1).symm
  | y :: l => by
    simp only [List.map, prodmod, List.length, ppow]
    rw [prodmod_map q a hq0 h1 l, mul4 q a y _ _ hq0]

/-- A product of nonzero residues is nonzero. -/
theorem prodmod_ne_zero (q : Nat) (hq : Irreducible q) :
    ∀ l : List Nat, (∀ y ∈ l, y ≠ 0 ∧ y < 2 ^ q.log2) → prodmod q l ≠ 0
  | [], _ => Nat.one_ne_zero
  | a :: l, hl => by
    intro h0
    have ha := hl a List.mem_cons_self
    rcases pmulmod_eq_zero q a (prodmod q l) hq ha.2
        (prodmod_lt q (irreducible_ne_zero q hq) (irreducible_one_lt_pow q hq) l) h0 with h | h
    · exact ha.1 h
    · exact prodmod_ne_zero q hq l (fun y hy => hl y (List.mem_cons_of_mem a hy)) h

/-! ### Fermat -/

/-- The nonzero residues modulo a polynomial of degree n: 1, 2, …, 2^n − 1. -/
def nonzeroResidues (n : Nat) : List Nat := List.range' 1 (2 ^ n - 1)

theorem mem_nonzeroResidues (n y : Nat) : y ∈ nonzeroResidues n ↔ y ≠ 0 ∧ y < 2 ^ n := by
  unfold nonzeroResidues
  rw [List.mem_range'_1]
  have := Nat.two_pow_pos n
  omega

theorem nonzeroResidues_nodup (n : Nat) : (nonzeroResidues n).Nodup := List.nodup_range'

theorem nonzeroResidues_length (n : Nat) : (nonzeroResidues n).length = 2 ^ n - 1 := List.length_range'

theorem nodup_map_of_injOn {f : Nat → Nat} : ∀ {l : List Nat}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_of_injOn hnd'.2
      (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hya : y = a := hinj y (List.mem_cons_of_mem a hy) a List.mem_cons_self hfy
    rw [hya] at hy
    exact hnd'.1 hy

/-- a^(2^n − 1) = 1 for every nonzero residue a modulo an irreducible q of degree n. -/
theorem fermat_pred (q a : Nat) (hq : Irreducible q) (ha0 : a ≠ 0) (ha : a < 2 ^ q.log2) :
    ppow q a (2 ^ q.log2 - 1) = 1 := by
  have hq0 := irreducible_ne_zero q hq
  have h1 := irreducible_one_lt_pow q hq
  have hmem := mem_nonzeroResidues q.log2
  have hinv := pmulmod_inv q a hq ha0 ha
  have hperm : ((nonzeroResidues q.log2).map (pmulmod q a)).Perm (nonzeroResidues q.log2) := by
    refine (List.perm_ext_iff_of_nodup ?_ (nonzeroResidues_nodup _)).mpr ?_
    · exact nodup_map_of_injOn (nonzeroResidues_nodup _) (fun x hx y hy hxy =>
        pmulmod_cancel q a x y hq ha0 ha ((hmem x).mp hx).2 ((hmem y).mp hy).2 hxy)
    · intro z
      constructor
      · intro hz
        obtain ⟨y, hy, hyz⟩ := List.mem_map.mp hz
        have hy' := (hmem y).mp hy
        rw [← hyz]
        refine (hmem _).mpr ⟨fun h0 => ?_, pmulmod_lt q a y hq0⟩
        rcases pmulmod_eq_zero q a y hq ha hy'.2 h0 with h | h
        · exact ha0 h
        · exact hy'.1 h
      · intro hz
        have hz' := (hmem z).mp hz
        refine List.mem_map.mpr ⟨pmulmod q (pinv q a) z, (hmem _).mpr ⟨fun h0 => ?_, pmulmod_lt q _ z hq0⟩, ?_⟩
        · rcases pmulmod_eq_zero q (pinv q a) z hq (pinv_lt q a hq0) hz'.2 h0 with h | h
          · rw [h, pmulmod_zero_right q a hq0] at hinv
            exact absurd hinv Nat.zero_ne_one
          · exact hz'.1 h
        · rw [← pmulmod_assoc q _ _ _ hq0, hinv, pmulmod_one q z hq0 hz'.2]
  have hprod := prodmod_perm q hq0 hperm
  rw [prodmod_map q a hq0 h1, nonzeroResidues_length] at hprod
  have hP0 := prodmod_ne_zero q hq (nonzeroResidues q.log2) (fun y hy => (hmem y).mp hy)
  have hPlt := prodmod_lt q hq0 h1 (nonzeroResidues q.log2)
  apply pmulmod_cancel q (prodmod q (nonzeroResidues q.log2)) _ _ hq hP0 hPlt (ppow_lt q a hq0 h1 _) h1
  rw [pmulmod_comm q (prodmod q (nonzeroResidues q.log2)) (ppow q a (2 ^ q.log2 - 1)), hprod,
    pmulmod_one_right q _ hq0 hPlt]

/-- **Fermat's little theorem in GF(2)[x]/q**, q irreducible of degree n: a^(2^n) = a for every residue a. -/
theorem fermat (q a : Nat) (hq : Irreducible q) (ha : a < 2 ^ q.log2) : ppow q a (2 ^ q.log2) = a := by
  have hq0 := irreducible_ne_zero q hq
  have hpos : 2 ^ q.log2 = (2 ^ q.log2 - 1) + 1 := by have := Nat.two_pow_pos q.log2; omega
  rw [hpos]
  show pmulmod q a (ppow q a (2 ^ q.log2 - 1)) = a
  by_cases ha0 : a = 0
  · rw [ha0, pmulmod_zero_left q _ hq0]
  · rw [fermat_pred q a hq ha0 ha, pmulmod_one_right q a hq0 ha]

/-! ### x^(2^d) + x -/

theorem pmul_two (b : Nat) : pmul 2 b = b <<< 1 := by
  have h := pmul_pow_left 1 b
  rwa [Nat.pow_one] at h

/-- x^k modulo q is (x mod q)^k: the monomial 1 <<< k is x^k. -/
theorem prem_monomial (q : Nat) (hq0 : q ≠ 0) (h1 : 1 < 2 ^ q.log2) :
    ∀ k, prem (1 <<< k) q = ppow q (prem 2 q) k
  | 0 => prem_of_lt 1 q hq0 h1
  | k + 1 => by
    have hx : (1 <<< (k + 1) : Nat) = pmul 2 (1 <<< k) := by rw [pmul_two, Nat.shiftLeft_add]
    rw [hx, ← prem_pmul_left _ _ _ hq0, ← prem_pmul_right _ _ _ hq0, prem_monomial q hq0 h1 k]
    rfl

/-- **IRL-001.** An irreducible g of degree d divides x^(2^d) + x: the remainder of x^(2^d) + x by g is 0. -/
theorem x_pow_two_pow_dvd (g : Nat) (hg : Irreducible g) : prem ((1 <<< (2 ^ Nat.log2 g)) ^^^ 2) g = 0 := by
  have hg0 := irreducible_ne_zero g hg
  rw [prem_xor _ _ _ hg0, prem_monomial g hg0 (irreducible_one_lt_pow g hg), fermat g _ hg (prem_lt 2 g hg0),
    Nat.xor_self]

end
end Irl
