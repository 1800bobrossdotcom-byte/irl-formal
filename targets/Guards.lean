/-
Guards on the register's statements (docs/open-problems.md): a solution proves its `Target`, but a `Target` can be wrong
in two quiet ways. Its hypotheses can be impossible to meet, so it is true of nothing; or it can be so weak that it
would hold of the wrong thing too. Each guard below answers one of those for one problem, kernel-checked:

  non-vacuity  — the hypotheses can be met, by a named witness;
  adversarial  — a near miss is false: drop a hypothesis, nudge the polynomial, or use the naive encoding, and the
                 statement fails, so it is not true for free.

The practice, both halves, is Alexander S. Donahue's (the NonVacuity and Adversarial files of his unsolved-mathematics
atlas, November 2026); the guards are ours. They are judged with the solutions (scripts/lean-judge.mjs): same
sandbox, same six kernels, standard axioms only; each statement here is its own specification, so it mentions only
names the problems define. Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.Guards
open Irl IRL.Targets

/-! ### IRL-001: an irreducible g of degree d divides x^(2^d) + x -/

/-- Non-vacuity: some polynomial is irreducible (GCM's, IRL-002), so the hypothesis can be met. -/
theorem op001_hypothesis_met : ∃ g : Nat, Irreducible2 g := by
  exact ⟨gcmPoly, gcm_poly_irreducible⟩

/-- Adversarial: without irreducibility the conclusion fails. x^2 + 1 = (x + 1)^2 doesn't divide x^4 + x. -/
theorem op001_needs_irreducible : prem ((1 <<< (2 ^ Nat.log2 5)) ^^^ 2) 5 ≠ 0 ∧ ¬ Irreducible2 5 := by
  refine ⟨by decide, fun h => ?_⟩
  rcases h.2 3 3 (by decide) with h3 | h3 <;> exact absurd h3 (by decide)

/-! ### IRL-002: GCM's polynomial is irreducible -/

/-- Adversarial: one bit away, x^128 + x^7 + x^2 + 1 is reducible (x + 1 divides it: an even number of terms). -/
theorem op002_near_miss_reducible : ¬ Irreducible2 ((1 <<< 128) ||| 133) := by
  intro h
  rcases h.2 3 (pquot ((1 <<< 128) ||| 133) 3) (by decide +kernel) with h3 | hq
  · exact absurd h3 (by decide)
  · exact absurd hq (by decide +kernel)

/-- Adversarial: and x^128 + x^7 + x^2 + x, divisible by x. -/
theorem op002_near_miss_divisible_by_x : ¬ Irreducible2 ((1 <<< 128) ||| 134) := by
  intro h
  rcases h.2 2 (pquot ((1 <<< 128) ||| 134) 2) (by decide +kernel) with h2 | hq
  · exact absurd h2 (by decide)
  · exact absurd hq (by decide +kernel)

/-! ### IRL-003: every nonzero element has an inverse -/

/-- Adversarial: the `0 < a` hypothesis is needed. 0 has no inverse under the code's multiplication. -/
theorem op003_zero_has_no_inverse : ¬ ∃ b : Nat, b < 2 ^ 128 ∧ mulmod gcmPoly 0 b = 1 := by
  intro ⟨b, hb, h⟩
  rw [mulmod_eq_pmulmod _ _ _ gcmPoly_log2 (Nat.two_pow_pos _) hb, pmulmod_zero_left _ _ gcmPoly_ne_zero] at h
  exact absurd h (by decide)

/-! ### IRL-005: XOR with one uniform source is uniform -/

/-- Non-vacuity: an instance with content: n = 2, the other source biased (0 twice, 3 once), each z still comes up
3 times in the 12 pairs. -/
theorem op005_instance : ((List.range (2 ^ 2)).flatMap (fun x => [0, 0, 3].map (fun y => x ^^^ y))).count 1 = 3 := by
  decide

/-- Adversarial: the uniform source is what does it. Two biased sources (each 0, 0, 3) give 1 never and 0 five times in nine. -/
theorem op005_needs_uniform : ([0, 0, 3].flatMap (fun x => [0, 0, 3].map (fun y => x ^^^ y))).count 1 = 0 ∧
    ([0, 0, 3].flatMap (fun x => [0, 0, 3].map (fun y => x ^^^ y))).count 0 = 5 := by
  decide

/-! ### IRL-006: fair dice give uniform bits -/

/-- Non-vacuity: with two rolls, all 36 sequences give at least two bits, and 9 of them begin 1, 0: the statement's
fraction is about every sequence, not an empty set. -/
theorem op006_instance :
    ((OP006.rollsOf 2).filter (fun rs => decide ([true, false].length ≤ (OP006.diceBits rs).length))).length = 36 ∧
    ((OP006.rollsOf 2).filter (fun rs => [true, false].isPrefixOf (OP006.diceBits rs))).length = 9 := by
  decide

/-- Adversarial: the statement catches the classic bias. With the naive encoding, every roll giving the two low bits
of its value less one (so 5 and 6 repeat 1 and 2), one roll begins 0, 0 twice in six (faces 1 and 5), not once in
four. -/
theorem op006_naive_encoding_biased :
    2 ^ 2 * ((OP006.rollsOf 1).filter (fun rs => [false, false].isPrefixOf
        (rs.flatMap (fun r => [decide ((r - 1) % 4 / 2 = 1), decide ((r - 1) % 2 = 1)])))).length ≠
      ((OP006.rollsOf 1).filter (fun rs =>
        decide (2 ≤ (rs.flatMap (fun r => [decide ((r - 1) % 4 / 2 = 1), decide ((r - 1) % 2 = 1)])).length))).length := by
  decide

/-! ### IRL-007: the Shamir library's field is a field -/

/-- Adversarial: one bit away, x^8 + x^4 + x^3 + x is divisible by x; and 0 has no inverse modulo 0x11b. -/
theorem op007_near_miss_and_zero : ¬ Irreducible2 0x11a ∧ ¬ ∃ b : Nat, b < 256 ∧ pmulmod 0x11b 0 b = 1 := by
  refine ⟨fun h => ?_, fun ⟨b, _, hb⟩ => ?_⟩
  · rcases h.2 2 0x8d (by decide) with h2 | h8 <;> exact absurd (by assumption) (by decide)
  · rw [pmulmod_zero_left _ _ (by decide)] at hb
    exact absurd hb (by decide)

end IRL.Targets.Guards

#print axioms IRL.Targets.Guards.op001_hypothesis_met
#print axioms IRL.Targets.Guards.op001_needs_irreducible
#print axioms IRL.Targets.Guards.op002_near_miss_reducible
#print axioms IRL.Targets.Guards.op002_near_miss_divisible_by_x
#print axioms IRL.Targets.Guards.op003_zero_has_no_inverse
#print axioms IRL.Targets.Guards.op005_instance
#print axioms IRL.Targets.Guards.op005_needs_uniform
#print axioms IRL.Targets.Guards.op006_instance
#print axioms IRL.Targets.Guards.op006_naive_encoding_biased
#print axioms IRL.Targets.Guards.op007_near_miss_and_zero
