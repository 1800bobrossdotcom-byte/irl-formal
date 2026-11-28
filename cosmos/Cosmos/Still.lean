/-
T5, no still medium: given the Friedmann acceleration equation with no cosmological constant, matter with ρ + 3p > 0
can't sit static: its scale factor accelerates. The Friedmann equation is a hypothesis here (units with c = 1), not
derived from general relativity. Tier A, given that equation.

T5b, an addition: with a cosmological constant the scale is unaccelerated (a'' = 0) exactly when Λ = 4πG(ρ + 3p).
That is acceleration, not motion: standing still also needs a' = 0, which this doesn't give, so the balance is
necessary for stillness, not sufficient. Our own universe passed through a'' = 0 while expanding. The balance with
a' = 0 as well is Einstein's static universe of 1917; that it is unstable (Eddington, 1930) needs the dynamics and isn't
proved here.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Cosmos

/-- With Λ = 0 and ρ + 3p > 0 the scale factor accelerates (inward): a'' ≠ 0. `_ha` isn't needed: a'' = 0 makes
a''/a zero for any a, and the right side is negative. -/
theorem no_still_medium (G a a'' ρ p : ℝ) (hG : 0 < G) (_ha : 0 < a) (hm : 0 < ρ + 3 * p)
    (friedmann : a'' / a = -(4 * Real.pi * G / 3) * (ρ + 3 * p)) : a'' ≠ 0 := by
  intro h0
  rw [h0, zero_div] at friedmann
  have : 0 < 4 * Real.pi * G / 3 * (ρ + 3 * p) := by positivity
  linarith

/-- T5b: with a cosmological constant Λ, the scale is unaccelerated (a'' = 0) exactly when Λ = 4πG(ρ + 3p).
Standing still also needs a' = 0, which this does not give: balance is necessary for stillness, not sufficient. -/
theorem unaccelerated_iff_balanced (G Λ a a'' ρ p : ℝ) (ha : 0 < a)
    (friedmann : a'' / a = -(4 * Real.pi * G / 3) * (ρ + 3 * p) + Λ / 3) :
    a'' = 0 ↔ Λ = 4 * Real.pi * G * (ρ + 3 * p) := by
  constructor
  · intro h0
    rw [h0, zero_div] at friedmann
    linarith
  · intro hΛ
    rw [hΛ] at friedmann
    have : a'' / a = 0 := by rw [friedmann]; ring
    rcases (div_eq_zero_iff.mp this) with h | h
    · exact h
    · exact absurd h ha.ne'

end Cosmos
