/-
T6, finished: for a reversible flow, the state at any one time fixes the whole history. Tier A, given a reversible
flow: the flow law `hadd` holds for every real time, negative ones too, so the flow runs backwards as well as forwards.
That is more than determinism, which would only say that the future follows from the present.

This is modest. It says a reversible history is one object. It doesn't prove the world's evolution is reversible
(whether information survives a horizon is an open question in physics, and T1 counts a horizon), and it doesn't prove
that all times exist at once.
-/
import Mathlib.Basic.Real.Basic

namespace Cosmos

/-- A history of the reversible flow `φ` (`hadd` for every real s and t, negative ones too) is fixed by its state at
any single time `t0`, earlier times included. `_h0` (the flow does nothing in no time) is part of what a flow is but
isn't needed for this step. -/
theorem finished {X : Type} (φ : ℝ → X → X)
    (_h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (h : ℝ → X) (hh : ∀ t, h t = φ t (h 0)) (t0 t : ℝ) :
    h t = φ (t - t0) (h t0) := by
  rw [hh t, hh t0, ← hadd, sub_add_cancel]

/-- T6b, an addition: two histories of the same reversible flow that agree at one moment agree at every moment, earlier
ones included. -/
theorem one_moment_fixes_all {X : Type} (φ : ℝ → X → X)
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (h g : ℝ → X) (hh : ∀ t, h t = φ t (h 0)) (hg : ∀ t, g t = φ t (g 0))
    (t0 : ℝ) (same : h t0 = g t0) : h = g := by
  funext t
  rw [finished φ h0 hadd h hh t0 t, finished φ h0 hadd g hg t0 t, same]

end Cosmos
