module

/-
Theorem V, reverse-engineered (docs/formal.md, section 18): non-perturbative curved AdS discrete Gauss–Bonnet
conservation and the supercritical pinch deficit. The statement came to IRL as a screenshot of a result sheet
(HolographyCurvature.lean, Alexander S. Donahue's holography work, no repository to read), so the definitions
below are reconstructed from the formula and then checked against it exactly:

  On the (p+1)-regular tree T_p, re-weight one interior edge e to w = e^(−σ) (its length becomes 1/w). With
  κ the Ollivier–Ricci curvature of an edge (1 − W₁/d: the Kantorovich cost of moving one endpoint's one-step
  walk to the other's, over the edge's length) and κ_AdS(p) = 2(1 − p)/(p + 1) the curvature of every edge of
  the unit tree,

      Σ_{e''} (κ_{e''}(w) − κ_AdS(p))  =  0                       for w ≤ p  (every stretch, every subcritical pinch)
                                       =  −2(w − p)/(w + p) < 0     for w > p  (a supercritical pinch).

  Only 2p + 1 edges move: e itself and the p edges at each of its endpoints (an edge further out never sees
  e in its walks or in the distances between them; tests/curvature.test.js shows that on an actual tree).
  Walks step along an edge with probability proportional to its weight, with no laziness.

How it is proved here, at IRL Formal's standard (no library beyond Lean's own):
  * each affected edge's transport problem is written by class — v's mass, the far neighbours' mass — as a
    handful of rationals with linear constraints, masses scaled by (w + p) (and (p + 1) for the neighbour
    edges) and lengths by w, so every quantity is a polynomial and nothing divides by a variable inside a plan;
  * costE_le / costF_le are the dual bounds: every feasible plan costs at least the closed form (the surplus is
    2·(mass sent the long way), visibly nonnegative), and costE_achieved / costF_achieved exhibit a plan that
    costs exactly that — the primal-dual certificate, so the closed form is the transport cost, not a bound;
  * the curvatures are then 1 − (scaled cost)/(scale), and the conservation and the deficit are field identities.
  The Nat version at the end is the theorem for a branching number p ≥ 2 as a natural number.

What this does not do: model the infinite tree as an object (locality is argued, and checked exactly by the test);
say anything about the holographic reading of the formula. It is the discrete mathematics, kernel-checked.
-/

namespace Irl

@[expose] public section

/-! ### The re-weighted edge e = (u, v)

Masses scaled by (w + p): from u, the walk puts w on v and 1 on each of u's p other neighbours; from v, w on u
and 1 on each of v's p others. Lengths scaled by w: e has length 1, every other edge w. A transport plan from
u's walk to v's, by class: v→u, v→(v's others), (u's others)→u, (u's others)→(v's others). -/

structure PlanE where
  vu : Rat
  vV : Rat
  Uu : Rat
  UV : Rat

/-- Nonnegative, and with the right marginals: what leaves v (w) and u's others (p); what reaches u (w) and v's
others (p). -/
def PlanE.Feasible (w p : Rat) (π : PlanE) : Prop :=
  0 ≤ π.vu ∧ 0 ≤ π.vV ∧ 0 ≤ π.Uu ∧ 0 ≤ π.UV ∧
  π.vu + π.vV = w ∧ π.Uu + π.UV = p ∧ π.vu + π.Uu = w ∧ π.vV + π.UV = p

/-- Its cost: v→u crosses e (length 1), v→others and others→u are one unit edge (w), others→others cross two
unit edges and e (2w + 1). -/
def PlanE.cost (w : Rat) (π : PlanE) : Rat :=
  π.vu + w * π.vV + w * π.Uu + (2 * w + 1) * π.UV

/-- The least cost. The plan sends as much as it can the short way (v's mass straight across to u's others'
targets, u's others straight to … ) until a marginal runs out: at w ≤ p that is v's mass, past it the others'. -/
def costE (w p : Rat) : Rat :=
  if w ≤ p then 2 * p * w + p - w else w + 2 * p * w - p

/-- The dual bound: every feasible plan costs at least costE. The surplus is twice the mass sent the long way. -/
theorem costE_le (w p : Rat) (π : PlanE) (h : π.Feasible w p) : costE w p ≤ π.cost w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold PlanE.cost costE
  by_cases hwp : w ≤ p
  · rw [if_pos hwp]
    have key : π.vu + w * π.vV + w * π.Uu + (2 * w + 1) * π.UV = (2 * p * w + p - w) + 2 * π.vu := by grind
    grind
  · rw [if_neg hwp]
    have key : π.vu + w * π.vV + w * π.Uu + (2 * w + 1) * π.UV = (w + 2 * p * w - p) + 2 * π.UV := by grind
    grind

/-- The primal certificate: a feasible plan that costs exactly costE. -/
theorem costE_achieved (w p : Rat) (hw : 0 ≤ w) (hp : 0 ≤ p) :
    ∃ π : PlanE, π.Feasible w p ∧ π.cost w = costE w p := by
  by_cases hwp : w ≤ p
  · refine ⟨⟨0, w, w, p - w⟩, ?_, ?_⟩
    · dsimp only [PlanE.Feasible]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    · dsimp only [PlanE.cost, costE]
      rw [if_pos hwp]
      grind
  · refine ⟨⟨w - p, p, p, 0⟩, ?_, ?_⟩
    · dsimp only [PlanE.Feasible]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    · dsimp only [PlanE.cost, costE]
      rw [if_neg hwp]
      grind

/-- κ_e = 1 − W₁/(1/w) = 1 − w·W₁; with the scaling, 1 − costE/(w + p). -/
def kappaE (w p : Rat) : Rat := 1 - costE w p / (w + p)

/-! ### An edge beside it, f = (u, u₁)

Masses scaled by (w + p)(p + 1): from u, w(p + 1) on v and (p + 1) on each of u's p others (u₁ among them);
from u₁, (w + p) on u and (w + p) on each of u₁'s p far neighbours. Lengths scaled by w: e is 1, every other
edge w. Classes: v→u (1), v→far (2w + 1), u₁→u (w), u₁→far (w), the other p − 1 of u's neighbours→u (w),
others→far (3w). -/

structure PlanF where
  vu : Rat
  vF : Rat
  nu : Rat
  nF : Rat
  ou : Rat
  oF : Rat

def PlanF.Feasible (w p : Rat) (π : PlanF) : Prop :=
  0 ≤ π.vu ∧ 0 ≤ π.vF ∧ 0 ≤ π.nu ∧ 0 ≤ π.nF ∧ 0 ≤ π.ou ∧ 0 ≤ π.oF ∧
  π.vu + π.vF = w * (p + 1) ∧ π.nu + π.nF = p + 1 ∧ π.ou + π.oF = (p - 1) * (p + 1) ∧
  π.vu + π.nu + π.ou = w + p ∧ π.vF + π.nF + π.oF = p * (w + p)

def PlanF.cost (w : Rat) (π : PlanF) : Rat :=
  π.vu + (2 * w + 1) * π.vF + w * π.nu + w * π.nF + w * π.ou + 3 * w * π.oF

/-- The least cost: u is filled from v and from u's other neighbours (each saves 2w against the far targets),
never from u₁, whose mass goes to its own far side. -/
def costF (w p : Rat) : Rat :=
  (2 * w + 1) * (w * (p + 1)) + w * (3 * p - 2) * (p + 1) - 2 * w * (w + p)

/-- The dual bound: the surplus of any feasible plan is 2w times the mass u₁ sends back to u. -/
theorem costF_le (w p : Rat) (hw : 0 ≤ w) (π : PlanF) (h : π.Feasible w p) : costF w p ≤ π.cost w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have key : π.cost w = costF w p + (2 * w) * π.nu := by
    unfold PlanF.cost costF
    grind
  have hnn : 0 ≤ (2 * w) * π.nu := Rat.mul_nonneg (by grind) h3
  grind

/-- The primal certificate, for p ≥ 2: at w ≥ 1 v's mass alone fills u; below, u's other neighbours do. -/
theorem costF_achieved (w p : Rat) (hw : 0 < w) (hp : 2 ≤ p) :
    ∃ π : PlanF, π.Feasible w p ∧ π.cost w = costF w p := by
  have hp1 : 0 ≤ (p - 1) * (p + 1) := Rat.mul_nonneg (by grind) (by grind)
  by_cases h1 : 1 ≤ w
  · have hprod : 0 ≤ (w - 1) * p := Rat.mul_nonneg (by grind) (by grind)
    refine ⟨⟨w + p, w * (p + 1) - (w + p), 0, p + 1, 0, (p - 1) * (p + 1)⟩, ?_, ?_⟩
    · dsimp only [PlanF.Feasible]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    · dsimp only [PlanF.cost, costF]
      grind
  · have hprod : 0 ≤ (p - 2) * (p + 1) := Rat.mul_nonneg (by grind) (by grind)
    have hwp : 0 ≤ w * (p + 1) := Rat.mul_nonneg (by grind) (by grind)
    refine ⟨⟨0, w * (p + 1), 0, p + 1, w + p, (p - 1) * (p + 1) - (w + p)⟩, ?_, ?_⟩
    · dsimp only [PlanF.Feasible]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    · dsimp only [PlanF.cost, costF]
      grind

/-- κ_f = 1 − W₁ (f has length 1); with the scaling, 1 − costF/(w(w + p)(p + 1)). -/
def kappaF (w p : Rat) : Rat := 1 - costF w p / (w * (w + p) * (p + 1))

/-- Every edge of the unit (p+1)-regular tree: 2(1 − p)/(p + 1). Flat at p = 1 (the line), negative beyond. -/
def kappaAdS (p : Rat) : Rat := 2 * (1 - p) / (p + 1)

/-! ### Closed forms and the unit tree -/

theorem kappaE_subcritical (w p : Rat) (hw : 0 < w) (hp : 0 < p) (h : w ≤ p) :
    kappaE w p = 2 * w * (1 - p) / (w + p) := by
  unfold kappaE costE
  rw [if_pos h]
  grind

theorem kappaE_supercritical (w p : Rat) (hw : 0 < w) (hp : 0 < p) (h : p < w) :
    kappaE w p = 2 * p * (1 - w) / (w + p) := by
  unfold kappaE costE
  rw [if_neg (by grind)]
  grind

/-- With e at unit weight, e has the tree's curvature … -/
theorem kappaE_one (p : Rat) (hp : 1 ≤ p) : kappaE 1 p = kappaAdS p := by
  unfold kappaE kappaAdS costE
  rw [if_pos hp]
  grind

/-- … and so does its neighbour. -/
theorem kappaF_one (p : Rat) (hp : 1 ≤ p) : kappaF 1 p = kappaAdS p := by
  unfold kappaF kappaAdS costF
  grind

/-! ### The theorem -/

/-- The integrated change of curvature over the 2p + 1 edges that move: e, and the p edges at each endpoint. -/
def integrated (w p : Rat) : Rat :=
  (kappaE w p - kappaAdS p) + 2 * p * (kappaF w p - kappaAdS p)

/-- **Conservation.** For every stretch and every subcritical pinch (w ≤ p), the tree's integrated curvature is
exactly what it was. -/
theorem curved_ads_gauss_bonnet_subcritical (w p : Rat) (hw : 0 < w) (hp : 2 ≤ p) (h : w ≤ p) :
    integrated w p = 0 := by
  unfold integrated kappaE kappaF kappaAdS costE costF
  rw [if_pos h]
  grind

/-- **The pinch deficit.** Past the critical weight the tree loses exactly 2(w − p)/(w + p). -/
theorem curved_ads_supercritical_pinch_deficit (w p : Rat) (hw : 0 < w) (hp : 2 ≤ p) (h : p < w) :
    integrated w p = -2 * (w - p) / (w + p) := by
  unfold integrated kappaE kappaF kappaAdS costE costF
  rw [if_neg (by grind)]
  grind

/-- The deficit is a loss: negative for every supercritical pinch. -/
theorem pinch_deficit_neg (w p : Rat) (hw : 0 < w) (hp : 2 ≤ p) (h : p < w) : integrated w p < 0 := by
  rw [curved_ads_supercritical_pinch_deficit w p hw hp h]
  apply Classical.byContradiction
  intro hnot
  have hq : 0 ≤ -2 * (w - p) / (w + p) := by grind
  have hprod : 0 ≤ (-2 * (w - p) / (w + p)) * (w + p) := Rat.mul_nonneg hq (by grind)
  have hid : (-2 * (w - p) / (w + p)) * (w + p) = -2 * (w - p) := by grind
  grind

/-- The two regimes meet at the critical weight: both give 0 there (the deficit formula vanishes at w = p). -/
theorem deficit_continuous_at_critical (p : Rat) (hp : 2 ≤ p) :
    integrated p p = 0 ∧ -2 * (p - p) / (p + p) = 0 := by
  refine ⟨curved_ads_gauss_bonnet_subcritical p p (by grind) hp (by grind), ?_⟩
  grind

/-- The theorem with the branching number as a natural number p ≥ 2, both regimes in one line. -/
theorem curved_ads_gauss_bonnet (w : Rat) (p : Nat) (hw : 0 < w) (hp : 2 ≤ p) :
    integrated w p = if w ≤ (p : Rat) then 0 else -2 * (w - p) / (w + p) := by
  have hp' : (2 : Rat) ≤ (p : Rat) := by exact_mod_cast hp
  by_cases h : w ≤ (p : Rat)
  · rw [if_pos h]
    exact curved_ads_gauss_bonnet_subcritical w p hw hp' h
  · rw [if_neg h]
    exact curved_ads_supercritical_pinch_deficit w p hw hp' (by grind)

/-- Spot values, as tests/curvature.test.js computes them by min-cost flow: p = 2, w = 3 loses 2/5; w = 1/2 nothing. -/
example : integrated 3 2 = -2 / 5 := by
  unfold integrated kappaE kappaF kappaAdS costE costF
  rw [if_neg (by grind)]
  grind
example : integrated (1 / 2) 2 = 0 := by
  unfold integrated kappaE kappaF kappaAdS costE costF
  rw [if_pos (by grind)]
  grind

end
end Irl
