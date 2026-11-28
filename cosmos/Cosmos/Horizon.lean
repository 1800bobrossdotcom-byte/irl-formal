/-
The horizon count, the pixel and the nuclear scale (COSMOS_SPEC.md §3, T1 T2 T4), each conditional on the measured
values in `Cosmos`. Physics enters only as the fields of that structure (tier B), never as an axiom. The sources and
why each interval is what it is are in COSMOS_AUDIT.md.

π enters only through Mathlib's `Real.two_le_pi` and `Real.pi_le_four`: the margins are wide enough that 2 ≤ π ≤ 4
carries every bound here.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-- The measured values (tier B). Every theorem in this file is "given these". Units: m⁻², m², nats (units of
Boltzmann's k), kg, kg/m³.

* `Λ`: the cosmological constant. B1: dark energy is a constant Λ > 0, so a horizon of radius √(3/Λ) exists. The
  interval covers Planck 2018 (1.09e-52) and the local distance ladder's Hubble constant (about 1.28e-52).
* `lp2`: the Planck length squared, CODATA 2022 (2.61228e-70). B2: a horizon's entropy is its area over 4 lp²
  (Gibbons–Hawking), derived, never measured.
* `S_in`: the entropy of the contents. B3: about 1.2e103 k inside today's event horizon, 3.1e104 k in the whole
  observable universe, dominated by supermassive black holes (Egan & Lineweaver 2010); 1e105 bounds both.
* `M`: the mass-energy of the contents. B4: about 1.6e53 kg inside the horizon and 3.0e54 kg in the observable
  universe, every component counted (Planck 2018); 1e55 bounds both.
* `ρP`: the Planck density c⁵/(ħG²), 5.1548e96 from CODATA 2022. -/
structure Cosmos where
  Λ : ℝ
  lp2 : ℝ
  S_in : ℝ
  M : ℝ
  ρP : ℝ
  hΛ : 1.0e-52 ≤ Λ ∧ Λ ≤ 1.4e-52
  hlp : 2.61e-70 ≤ lp2 ∧ lp2 ≤ 2.62e-70
  hS : 0 < S_in ∧ S_in ≤ 1e105
  hM : 0 < M ∧ M ≤ 1e55
  hρ : 5.1e96 ≤ ρP

namespace Cosmos

/-- The horizon's entropy in nats: area 4π(3/Λ) over 4 lp², which is 3π / (Λ lp²). -/
noncomputable def S_hor (c : Cosmos) : ℝ := 3 * Real.pi / (c.Λ * c.lp2)

theorem Λ_lp2_lower (c : Cosmos) : 1.0e-52 * 2.61e-70 ≤ c.Λ * c.lp2 :=
  mul_le_mul c.hΛ.1 c.hlp.1 (by norm_num) (le_trans (by norm_num) c.hΛ.1)

theorem Λ_lp2_upper (c : Cosmos) : c.Λ * c.lp2 ≤ 1.4e-52 * 2.62e-70 :=
  mul_le_mul c.hΛ.2 c.hlp.2 (le_trans (by norm_num) c.hlp.1) (by norm_num)

/-- T1, numbered: given the measured values, the horizon holds between 10^122 and 10^123 nats. -/
theorem numbered (c : Cosmos) : (10 : ℝ) ^ 122 < c.S_hor ∧ c.S_hor < (10 : ℝ) ^ 123 := by
  have lo := c.Λ_lp2_lower
  have hi := c.Λ_lp2_upper
  have hp : 0 < c.Λ * c.lp2 := lt_of_lt_of_le (by norm_num) lo
  have π2 := Real.two_le_pi
  have π4 := Real.pi_le_four
  norm_num at lo hi
  unfold S_hor
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith

/-- T2, the pixel: given the measured values, the contents fill under 10^-17 of the horizon's count. -/
theorem pixel (c : Cosmos) : c.S_in / c.S_hor < (10 : ℝ) ^ (-17 : ℤ) := by
  have h1 := c.numbered.1
  have hpos : 0 < c.S_hor := lt_trans (by positivity) h1
  have hS := c.hS.2
  have e : (10 : ℝ) ^ (-17 : ℤ) = 1 / 10 ^ 17 := by norm_num
  rw [e, div_lt_iff₀ hpos]
  norm_num at hS ⊢
  linarith

/-- T4, the nuclear scale: given the measured values, all of the mass-energy, at Planck density, fits in a ball of
radius 10^-14 m. Stated without cube roots: the ball's capacity at Planck density exceeds M. -/
theorem nucleus (c : Cosmos) : c.M < (4 / 3) * Real.pi * (1e-14 : ℝ) ^ 3 * c.ρP := by
  have hM := c.hM.2
  have hρ := c.hρ
  have π2 := Real.two_le_pi
  norm_num at hM hρ ⊢
  nlinarith

end Cosmos
