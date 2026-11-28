/-
IRL-007 solved: shamir-secret-sharing's field is a field (docs/open-problems.md#irl-007). Its modulus
x^8 + x^4 + x^3 + x + 1 (0x11b) is irreducible, and every nonzero byte has an inverse modulo it. That the library's
log and exp tables compute this product is checked for all 65,536 pairs in tests/open-problems.test.js.

Irreducible: a factorization a · b = 0x11b with neither factor 1 has a factor of degree at most 7 (the degrees add up
to 8: pmul_testBit_top), and that factor divides 0x11b with remainder 0 (prem_eq); the kernel finds no such
divisor among the 254 polynomials of degree 1 to 7. Inverses: the table below, every entry checked by the kernel.
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP007
open Irl

/-- The inverse of each byte modulo 0x11b (0 for 0), the table AES calls the multiplicative inverse. -/
def invTable : List Nat := [
  0, 1, 141, 246, 203, 82, 123, 209, 232, 79, 41, 192, 176, 225, 229, 199,
  116, 180, 170, 75, 153, 43, 96, 95, 88, 63, 253, 204, 255, 64, 238, 178,
  58, 110, 90, 241, 85, 77, 168, 201, 193, 10, 152, 21, 48, 68, 162, 194,
  44, 69, 146, 108, 243, 57, 102, 66, 242, 53, 32, 111, 119, 187, 89, 25,
  29, 254, 55, 103, 45, 49, 245, 105, 167, 100, 171, 19, 84, 37, 233, 9,
  237, 92, 5, 202, 76, 36, 135, 191, 24, 62, 34, 240, 81, 236, 97, 23,
  22, 94, 175, 211, 73, 166, 54, 67, 244, 71, 145, 223, 51, 147, 33, 59,
  121, 183, 151, 133, 16, 181, 186, 60, 182, 112, 208, 6, 161, 250, 129, 130,
  131, 126, 127, 128, 150, 115, 190, 86, 155, 158, 149, 217, 247, 2, 185, 164,
  222, 106, 50, 109, 216, 138, 132, 114, 42, 20, 159, 136, 249, 220, 137, 154,
  251, 124, 46, 195, 143, 184, 101, 72, 38, 200, 18, 74, 206, 231, 210, 98,
  12, 224, 31, 239, 17, 117, 120, 113, 165, 142, 118, 61, 189, 188, 134, 87,
  11, 40, 47, 163, 218, 212, 228, 15, 169, 39, 83, 4, 27, 252, 172, 230,
  122, 7, 174, 99, 197, 219, 226, 234, 148, 139, 196, 213, 157, 248, 144, 107,
  177, 13, 214, 235, 198, 14, 207, 173, 8, 78, 215, 227, 93, 80, 30, 179,
  91, 35, 56, 52, 104, 70, 3, 140, 221, 156, 125, 160, 205, 26, 65, 28]

/-- The kernel checks each nonzero byte times its table entry is 1. -/
theorem invTable_check :
    (List.range 256).all (fun a => a == 0 || (decide (invTable.getD a 0 < 256) && pmulmod 0x11b a (invTable.getD a 0) == 1)) = true := by
  decide +kernel

/-- The kernel checks no polynomial of degree 1 to 7 divides 0x11b. -/
theorem no_small_divisor : (List.range 256).all (fun a => decide (a < 2) || prem 0x11b a != 0) = true := by
  decide +kernel

theorem inverses (a : Nat) (h0 : 0 < a) (h : a < 256) : ∃ b : Nat, b < 256 ∧ pmulmod 0x11b a b = 1 := by
  have := List.all_eq_true.mp invTable_check a (List.mem_range.mpr h)
  have ha : (a == 0) = false := by simp; omega
  simp only [ha, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨_, this.1, this.2⟩

/-- A factor of degree at most 7 of 0x11b would leave remainder 0. -/
theorem irreducible : Irreducible2 0x11b := by
  refine ⟨by decide, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := by intro h; subst h; simp [pmul_zero_left] at hab
  have hb0 : b ≠ 0 := by intro h; subst h; simp [pmul_zero_right] at hab
  have htop := pmul_testBit_top a b ha0 hb0
  rw [hab] at htop
  have hdeg : a.log2 + b.log2 ≤ 8 := by
    false_or_by_contra
    have : (0x11b : Nat).testBit (a.log2 + b.log2) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0x11b : Nat) < 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [this] at htop; exact Bool.false_ne_true htop
  -- the factor of smaller degree: degree at most 4 ≤ 7, so below 2^8; if it isn't 1 it's at least 2
  have small : ∀ x y, x ≠ 0 → x ≠ 1 → pmul y x = 0x11b → x.log2 ≤ 7 → False := by
    intro x y hx0 hx1 hyx hlog
    have hx2 : 2 ≤ x := by omega
    have hpow : 2 ^ (x.log2 + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : x < 256 := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := x)) hpow
    have hrem : prem 0x11b x = 0 := prem_eq 0x11b x hx0 y 0 (Nat.two_pow_pos x.log2) (by rw [Nat.xor_zero]; exact hyx)
    have := List.all_eq_true.mp no_small_divisor x (List.mem_range.mpr hlt)
    simp [hrem] at this; omega
  by_cases h1 : a = 1
  · exact Or.inl h1
  by_cases h2 : b = 1
  · exact Or.inr h2
  exfalso
  have hla : 1 ≤ a.log2 := (Nat.le_log2 ha0).mpr (by omega)
  have hlb : 1 ≤ b.log2 := (Nat.le_log2 hb0).mpr (by omega)
  exact small a b ha0 h1 (by rw [pmul_comm]; exact hab) (by omega)

theorem solves : Target := ⟨irreducible, inverses⟩

end IRL.Targets.OP007

#print axioms IRL.Targets.OP007.solves
