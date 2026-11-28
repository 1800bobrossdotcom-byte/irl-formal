module
public import Irl.Curvature

/-
Ollivier–Ricci curvature on weighted trees: Theorem V between two different branching numbers, and a leaf edge
that reads positive (docs/research/curvature-trees.md).

The setting: an edge of weight w has length 1/w; the one-step walk from a vertex moves
to each neighbour with probability proportional to the edge's weight, with no laziness; κ(x, y) = 1 − W₁(m_x, m_y)/d(x, y).
Irl/Curvature.lean proves the (p+1)-regular case of Theorem V. This file proves the same statement when the two ends of
the re-weighted edge have different branching numbers m and n (u has m other neighbours, v has n, all edges but e of
unit weight, every neighbour of u or v of degree at least 2):

    Σ_{f} (κ_f(w) − κ_f(1))  =  0                                   for w² ≤ mn
                             =  −2(w² − mn)/((w + m)(w + n)) < 0      for w² > mn.

The critical weight is the geometric mean √(mn) of the two branching numbers; at m = n = p it is p and the deficit is
Curvature.lean's −2(w − p)/(w + p). As there, the sum runs over the only edges that move: e and the m + n edges beside it
(docs/research/curvature-trees.md, Theorem 5, proves on paper that nothing further out moves on a tree). The far degree
of a neighbour edge's other end enters its curvature but not its change, so the sum needs no list of degrees.

How it is proved, at IRL Formal's standard (no library beyond Lean's own): each transport problem is written by class
with masses scaled by (w + m)(w + n) (and by (w + m)d for a neighbour edge) and lengths by w, so a plan is a handful of
rationals under linear constraints; costE2_le / costF2_le are the dual bounds (every feasible plan costs at least the
closed form, the surplus visibly nonnegative), costE2_achieved / costF2_achieved exhibit a plan that costs exactly that;
the curvatures are 1 − (scaled cost)/(scale); the theorem is a field identity. kappaE2_regular, kappaF2_regular and
integrated2_regular check that at m = n = p every definition here is Curvature.lean's.

The last section is the one-line transport of a leaf edge: when the other measure is a point mass there is nothing to
optimise, and κ = 1 − w·d_x/W_x is positive exactly when the leaf edge is lighter than the mean weight at its hub. That
is the counterexample to "a weighted tree has no positive edge"; with unit weights every leaf edge is flat.
-/

namespace Irl

@[expose] public section

/-! ### The re-weighted edge e = (u, v): m other neighbours at u, n at v

Masses scaled by (w + m)(w + n): from u, the walk puts w(w + n) on v and (w + n) on each of u's m others; from v,
w(w + m) on u and (w + m) on each of v's n others. Lengths scaled by w: e has length 1, every other edge w. A plan by
class: v→u, v→(v's others), (u's others)→u, (u's others)→(v's others). -/

structure PlanE2 where
  vu : Rat
  vV : Rat
  Uu : Rat
  UV : Rat

/-- Nonnegative, with the right marginals: what leaves v (w(w + n)) and u's others (m(w + n)); what reaches u
(w(w + m)) and v's others (n(w + m)). -/
def PlanE2.Feasible (w m n : Rat) (π : PlanE2) : Prop :=
  0 ≤ π.vu ∧ 0 ≤ π.vV ∧ 0 ≤ π.Uu ∧ 0 ≤ π.UV ∧
  π.vu + π.vV = w * (w + n) ∧ π.Uu + π.UV = m * (w + n) ∧ π.vu + π.Uu = w * (w + m) ∧ π.vV + π.UV = n * (w + m)

/-- v→u crosses e (length 1); v→others and others→u are one unit edge (w); others→others cross two unit edges and e. -/
def PlanE2.cost (w : Rat) (π : PlanE2) : Rat :=
  π.vu + w * π.vV + w * π.Uu + (2 * w + 1) * π.UV

/-- Every feasible plan costs this plus twice what v sends straight across to u; and v must send at least w² − mn
across once u's others cannot fill u's demand alone. -/
def costE2 (w m n : Rat) : Rat :=
  if w * w ≤ m * n then w * w * (m + n - 1) + 2 * w * m * n + m * n
  else w * w * (m + n - 1) + 2 * w * m * n + m * n + 2 * (w * w - m * n)

/-- The dual bound: every feasible plan costs at least costE2. -/
theorem costE2_le (w m n : Rat) (π : PlanE2) (h : π.Feasible w m n) : costE2 w m n ≤ π.cost w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have key : π.cost w = (w * w * (m + n - 1) + 2 * w * m * n + m * n) + 2 * π.vu := by
    unfold PlanE2.cost
    grind
  have hvu : w * w - m * n ≤ π.vu := by grind
  unfold costE2
  by_cases hc : w * w ≤ m * n
  · rw [if_pos hc]
    grind
  · rw [if_neg hc]
    grind

/-- The primal certificate: a feasible plan that costs exactly costE2. Below the critical weight v sends nothing
across; past it, u's others all go to u and v fills the gap. -/
theorem costE2_achieved (w m n : Rat) (hw : 0 ≤ w) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    ∃ π : PlanE2, π.Feasible w m n ∧ π.cost w = costE2 w m n := by
  have hwn : 0 ≤ w * (w + n) := Rat.mul_nonneg hw (by grind)
  have hwm : 0 ≤ w * (w + m) := Rat.mul_nonneg hw (by grind)
  have hmn : 0 ≤ m * (w + n) := Rat.mul_nonneg hm (by grind)
  have hnm : 0 ≤ n * (w + m) := Rat.mul_nonneg hn (by grind)
  by_cases hc : w * w ≤ m * n
  · refine ⟨⟨0, w * (w + n), w * (w + m), m * n - w * w⟩, ?_, ?_⟩
    · dsimp only [PlanE2.Feasible]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    · dsimp only [PlanE2.cost, costE2]
      rw [if_pos hc]
      grind
  · refine ⟨⟨w * w - m * n, n * (w + m), m * (w + n), 0⟩, ?_, ?_⟩
    · dsimp only [PlanE2.Feasible]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    · dsimp only [PlanE2.cost, costE2]
      rw [if_neg hc]
      grind

/-- κ_e = 1 − w·W₁; with the scaling, 1 − costE2/((w + m)(w + n)). -/
def kappaE2 (w m n : Rat) : Rat := 1 - costE2 w m n / ((w + m) * (w + n))

/-- Below the critical weight: p_u(2 − d_u) + p_v(2 − d_v) with p_u = w/(w + m) the chance the walk from u takes e. -/
theorem kappaE2_subcritical (w m n : Rat) (hw : 0 < w) (hm : 0 < m) (hn : 0 < n) (h : w * w ≤ m * n) :
    kappaE2 w m n = w / (w + m) * (1 - m) + w / (w + n) * (1 - n) := by
  have hden : 0 < (w + m) * (w + n) := Rat.mul_pos (by grind) (by grind)
  unfold kappaE2 costE2
  rw [if_pos h]
  grind

/-- Past it, the same minus 2(p_u + p_v − 1) = 2(w² − mn)/((w + m)(w + n)). -/
theorem kappaE2_supercritical (w m n : Rat) (hw : 0 < w) (hm : 0 < m) (hn : 0 < n) (h : m * n < w * w) :
    kappaE2 w m n = w / (w + m) * (1 - m) + w / (w + n) * (1 - n) - 2 * (w * w - m * n) / ((w + m) * (w + n)) := by
  have hden : 0 < (w + m) * (w + n) := Rat.mul_pos (by grind) (by grind)
  unfold kappaE2 costE2
  rw [if_neg (by grind)]
  grind

/-- At unit weight, the unit tree's edge between degrees m + 1 and n + 1: 2(1 − mn)/((1 + m)(1 + n)). -/
theorem kappaE2_one (m n : Rat) (hm : 1 ≤ m) (hn : 1 ≤ n) : kappaE2 1 m n = 2 * (1 - m * n) / ((1 + m) * (1 + n)) := by
  have h : (1 : Rat) * 1 ≤ m * n := by
    have := Rat.mul_le_mul_of_nonneg_left hn (by grind : (0 : Rat) ≤ m)
    grind
  have hden : 0 < (1 + m) * (1 + n) := Rat.mul_pos (by grind) (by grind)
  unfold kappaE2 costE2
  rw [if_pos h]
  grind

/-- The two orderings agree: w ≤ p and w² ≤ p² for positive w, p. -/
theorem sq_le_iff_le (w p : Rat) (hw : 0 < w) (hp : 0 < p) : w * w ≤ p * p ↔ w ≤ p := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hlt : p < w := by grind
    have : 0 < (w - p) * (w + p) := Rat.mul_pos (by grind) (by grind)
    grind
  · intro h
    have : 0 ≤ (p - w) * (p + w) := Rat.mul_nonneg (by grind) (by grind)
    grind

/-- At m = n = p this is Curvature.lean's kappaE: the critical weight √(p·p) is p. -/
theorem kappaE2_regular (w p : Rat) (hw : 0 < w) (hp : 0 < p) : kappaE2 w p p = kappaE w p := by
  have hden : 0 < (w + p) * (w + p) := Rat.mul_pos (by grind) (by grind)
  unfold kappaE2 kappaE costE2 costE
  by_cases h : w ≤ p
  · rw [if_pos ((sq_le_iff_le w p hw hp).mpr h), if_pos h]
    grind
  · have h2 : ¬ (w * w ≤ p * p) := fun hc => h ((sq_le_iff_le w p hw hp).mp hc)
    rw [if_neg h2, if_neg h]
    grind

/-! ### An edge beside it, f = (u, u₁), where u₁ has degree d

Masses scaled by (w + m)d: from u, wd on v and d on each of u's m others (u₁ among them); from u₁, (w + m) on u and
(w + m) on each of its d − 1 far neighbours. Lengths scaled by w: e is 1, every other edge w. Classes: v→u (1),
v→far (2w + 1), u₁→u (w), u₁→far (w), the other m − 1 of u's neighbours→u (w), others→far (3w). -/

structure PlanF2 where
  vu : Rat
  vF : Rat
  nu : Rat
  nF : Rat
  ou : Rat
  oF : Rat

def PlanF2.Feasible (w m d : Rat) (π : PlanF2) : Prop :=
  0 ≤ π.vu ∧ 0 ≤ π.vF ∧ 0 ≤ π.nu ∧ 0 ≤ π.nF ∧ 0 ≤ π.ou ∧ 0 ≤ π.oF ∧
  π.vu + π.vF = w * d ∧ π.nu + π.nF = d ∧ π.ou + π.oF = (m - 1) * d ∧
  π.vu + π.nu + π.ou = w + m ∧ π.vF + π.nF + π.oF = (d - 1) * (w + m)

def PlanF2.cost (w : Rat) (π : PlanF2) : Rat :=
  π.vu + (2 * w + 1) * π.vF + w * π.nu + w * π.nF + w * π.ou + 3 * w * π.oF

/-- The least cost: u₁'s mass goes to its own far side, never back to u. -/
def costF2 (w m d : Rat) : Rat := w * d * (m - 1) + 2 * w * (d - 1) * (w + m)

/-- The dual bound: the surplus of any feasible plan is 2w times the mass u₁ sends back to u. -/
theorem costF2_le (w m d : Rat) (hw : 0 ≤ w) (π : PlanF2) (h : π.Feasible w m d) : costF2 w m d ≤ π.cost w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have key : π.cost w = costF2 w m d + (2 * w) * π.nu := by
    unfold PlanF2.cost costF2
    grind
  have hnn : 0 ≤ (2 * w) * π.nu := Rat.mul_nonneg (by grind) h3
  grind

/-- The primal certificate, for m ≥ 2 and d ≥ 2: u is filled from v and from u's other neighbours, whichever runs
out first decides the split. -/
theorem costF2_achieved (w m d : Rat) (hw : 0 < w) (hm : 2 ≤ m) (hd : 2 ≤ d) :
    ∃ π : PlanF2, π.Feasible w m d ∧ π.cost w = costF2 w m d := by
  have hwd : 0 ≤ w * d := Rat.mul_nonneg (by grind) (by grind)
  have hmd : 0 ≤ (m - 1) * d := Rat.mul_nonneg (by grind) (by grind)
  by_cases hc : w * d ≤ w + m
  · -- v's mass all goes to u; the gap at u is filled by u's other neighbours.
    have hslack : 0 ≤ (d - 2) * (m - 1 + w) := Rat.mul_nonneg (by grind) (by grind)
    refine ⟨⟨w * d, 0, 0, d, w + m - w * d, (m - 1) * d - (w + m - w * d)⟩, ?_, ?_⟩
    · dsimp only [PlanF2.Feasible]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    · dsimp only [PlanF2.cost, costF2]
      grind
  · -- v's mass alone fills u; its remainder goes to the far side with everyone else's.
    refine ⟨⟨w + m, w * d - (w + m), 0, d, 0, (m - 1) * d⟩, ?_, ?_⟩
    · dsimp only [PlanF2.Feasible]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    · dsimp only [PlanF2.cost, costF2]
      grind

/-- κ_f = 1 − W₁ (f has length 1); with the scaling, 1 − costF2/(w(w + m)d). -/
def kappaF2 (w m d : Rat) : Rat := 1 - costF2 w m d / (w * (w + m) * d)

/-- In closed form: p_u(f)(2 − d_u) + p_{u₁}(f)(2 − d) with p_u(f) = 1/(w + m) and p_{u₁}(f) = 1/d. -/
theorem kappaF2_closed (w m d : Rat) (hw : 0 < w) (hm : 0 ≤ m) (hd : 0 < d) :
    kappaF2 w m d = (1 - m) / (w + m) + (2 - d) / d := by
  have hden : 0 < w * (w + m) * d := Rat.mul_pos (Rat.mul_pos hw (by grind)) hd
  unfold kappaF2 costF2
  grind

/-- Re-weighting e moves a neighbour edge by (1 − m)(1/(w + m) − 1/(1 + m)), whatever its far degree d. -/
theorem kappaF2_change (w m d : Rat) (hw : 0 < w) (hm : 0 ≤ m) (hd : 0 < d) :
    kappaF2 w m d - kappaF2 1 m d = (1 - m) * (1 / (w + m) - 1 / (1 + m)) := by
  rw [kappaF2_closed w m d hw hm hd, kappaF2_closed 1 m d (by grind) hm hd]
  grind

/-- At m = p, d = p + 1 this is Curvature.lean's kappaF. -/
theorem kappaF2_regular (w p : Rat) (hw : 0 < w) (hp : 0 < p) : kappaF2 w p (p + 1) = kappaF w p := by
  have hden : 0 < w * (w + p) * (p + 1) := Rat.mul_pos (Rat.mul_pos hw (by grind)) (by grind)
  unfold kappaF2 kappaF costF2 costF
  grind

/-! ### Three identities and the book-keeping, each on its own so that the algebra sees only what it needs -/

/-- At u, e's own share w(1 − m)/(w + m) and its m neighbours' changes sum to a quantity independent of w: the side
contributes (1 − m)/(1 + m), the unit tree's value, whatever w is. -/
theorem side_identity (w m : Rat) (hw : 0 < w) (hm : 0 ≤ m) :
    w / (w + m) * (1 - m) + m * ((1 - m) * (1 / (w + m) - 1 / (1 + m))) = (1 - m) / (1 + m) := by
  grind

/-- The unit tree's edge between degrees m + 1 and n + 1 is exactly the two sides' shares (nested division, which
the algebra handles directly). -/
theorem unit_identity_nested (m n : Rat) (hm : 0 < m) (hn : 0 < n) :
    (1 - m) / (1 + m) + (1 - n) / (1 + n) - 2 * (1 - m * n) / (1 + m) / (1 + n) = 0 := by
  grind

/-- The same with the product denominator kappaE2_one uses. -/
theorem unit_identity (m n : Rat) (hm : 0 < m) (hn : 0 < n) :
    (1 - m) / (1 + m) + (1 - n) / (1 + n) - 2 * (1 - m * n) / ((1 + m) * (1 + n)) = 0 := by
  have hconv : 2 * (1 - m * n) / ((1 + m) * (1 + n)) = 2 * (1 - m * n) / (1 + m) / (1 + n) := by
    have hinv : ((1 + m) * (1 + n))⁻¹ = (1 + n)⁻¹ * (1 + m)⁻¹ := Rat.inv_mul_rev _ _
    grind
  rw [hconv]
  exact unit_identity_nested m n hm hn

/-- Two sides and the middle: linear book-keeping. -/
theorem combine (X₁ X₂ Y₁ Y₂ Z P Q : Rat) (e₁ : X₁ + X₂ = P) (e₂ : Y₁ + Y₂ = Q) (e₃ : P + Q - Z = 0) :
    X₁ + Y₁ - Z + X₂ + Y₂ = 0 := by
  grind

/-- The same with the pinch deficit D carried along. -/
theorem combine_deficit (X₁ X₂ Y₁ Y₂ Z P Q D : Rat) (e₁ : X₁ + X₂ = P) (e₂ : Y₁ + Y₂ = Q) (e₃ : P + Q - Z = 0) :
    X₁ + Y₁ - D - Z + X₂ + Y₂ = -D := by
  grind

theorem neg_two_div (a b : Rat) : -(2 * a / b) = -2 * a / b := by
  grind

/-! ### The theorem -/

/-- The integrated change over the m + n + 1 edges that move: e, and the m + n edges beside it, each neighbour edge
moving by kappaF2_change. -/
def integrated2 (w m n : Rat) : Rat :=
  (kappaE2 w m n - kappaE2 1 m n) + m * ((1 - m) * (1 / (w + m) - 1 / (1 + m))) + n * ((1 - n) * (1 / (w + n) - 1 / (1 + n)))

/-- **Conservation.** For every weight up to the geometric mean of the two branching numbers, w² ≤ mn, the tree's
integrated curvature is exactly what it was. -/
theorem gauss_bonnet_mixed_subcritical (w m n : Rat) (hw : 0 < w) (hm : 2 ≤ m) (hn : 2 ≤ n) (h : w * w ≤ m * n) :
    integrated2 w m n = 0 := by
  unfold integrated2
  rw [kappaE2_subcritical w m n hw (by grind) (by grind) h, kappaE2_one m n (by grind) (by grind)]
  exact combine _ _ _ _ _ _ _ (side_identity w m hw (by grind)) (side_identity w n hw (by grind))
    (unit_identity m n (by grind) (by grind))

/-- **The pinch deficit.** Past it the tree loses exactly 2(w² − mn)/((w + m)(w + n)). -/
theorem pinch_deficit_mixed (w m n : Rat) (hw : 0 < w) (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m * n < w * w) :
    integrated2 w m n = -2 * (w * w - m * n) / ((w + m) * (w + n)) := by
  unfold integrated2
  rw [kappaE2_supercritical w m n hw (by grind) (by grind) h, kappaE2_one m n (by grind) (by grind)]
  exact (combine_deficit _ _ _ _ _ _ _ _ (side_identity w m hw (by grind)) (side_identity w n hw (by grind))
    (unit_identity m n (by grind) (by grind))).trans (neg_two_div _ _)

/-- The deficit is a loss. -/
theorem pinch_deficit_mixed_neg (w m n : Rat) (hw : 0 < w) (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m * n < w * w) :
    integrated2 w m n < 0 := by
  rw [pinch_deficit_mixed w m n hw hm hn h]
  apply Classical.byContradiction
  intro hnot
  have hq : 0 ≤ -2 * (w * w - m * n) / ((w + m) * (w + n)) := by grind
  have hden : 0 < (w + m) * (w + n) := Rat.mul_pos (by grind) (by grind)
  have hprod : 0 ≤ (-2 * (w * w - m * n) / ((w + m) * (w + n))) * ((w + m) * (w + n)) := Rat.mul_nonneg hq (by grind)
  have hid : (-2 * (w * w - m * n) / ((w + m) * (w + n))) * ((w + m) * (w + n)) = -2 * (w * w - m * n) := by grind
  grind

/-- The theorem with the branching numbers as natural numbers m, n ≥ 2, both regimes in one line. -/
theorem gauss_bonnet_mixed (w : Rat) (m n : Nat) (hw : 0 < w) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    integrated2 w m n = if w * w ≤ (m : Rat) * n then 0 else -2 * (w * w - m * n) / ((w + m) * (w + n)) := by
  have hm' : (2 : Rat) ≤ (m : Rat) := by exact_mod_cast hm
  have hn' : (2 : Rat) ≤ (n : Rat) := by exact_mod_cast hn
  by_cases h : w * w ≤ (m : Rat) * n
  · rw [if_pos h]
    exact gauss_bonnet_mixed_subcritical w m n hw hm' hn' h
  · rw [if_neg h]
    exact pinch_deficit_mixed w m n hw hm' hn' (by grind)

/-- At m = n = p this is Curvature.lean's integrated change, so the two theorems agree where they overlap. -/
theorem integrated2_regular (w p : Rat) (hw : 0 < w) (hp : 2 ≤ p) : integrated2 w p p = integrated w p := by
  have hd1 : 0 < (1 + p) * (1 + p) := Rat.mul_pos (by grind) (by grind)
  have hd2 : 0 < (w + p) * (w + p) := Rat.mul_pos (by grind) (by grind)
  unfold integrated2 integrated
  rw [kappaE2_regular w p hw (by grind), kappaE2_regular 1 p (by grind) (by grind), kappaE_one p (by grind),
    ← kappaF_one p (by grind), ← kappaF2_regular w p hw (by grind), ← kappaF2_regular 1 p (by grind) (by grind),
    kappaF2_change w p (p + 1) hw (by grind) (by grind)]
  grind

/-- Spot values, as tests/curvature.test.js and scripts/research/curvature-trees.mjs compute them by min-cost flow:
m = 2, n = 3, w = 3 (w² = 9 > 6) loses 2·3/(5·6) = 1/5; w = 2 (w² = 4 ≤ 6) nothing. -/
example : integrated2 3 2 3 = -1 / 5 := by
  rw [pinch_deficit_mixed 3 2 3 (by grind) (by grind) (by grind) (by grind)]
  grind
example : integrated2 2 2 3 = 0 := gauss_bonnet_mixed_subcritical 2 2 3 (by grind) (by grind) (by grind) (by grind)

/-! ### A leaf edge

For an edge (x, y) with y a leaf, m_y is the point mass at x, so every plan moves all of m_x to x and there is nothing
to optimise: each of x's d_x neighbours z sends mass w_xz/W_x over length 1/w_xz, costing 1/W_x, so W₁ = d_x/W_x and
κ = 1 − w·d_x/W_x with w the leaf edge's weight and W_x = w + α the total weight at x. -/

def kappaLeaf (w α d : Rat) : Rat := 1 - w * d / (w + α)

/-- Positive exactly when the leaf edge is lighter than the mean weight at its hub, w < W_x/d_x. -/
theorem kappaLeaf_pos_iff (w α d : Rat) (hw : 0 < w) (hα : 0 ≤ α) (hd : 0 < d) :
    0 < kappaLeaf w α d ↔ w * d < w + α := by
  unfold kappaLeaf
  have hden : 0 < w + α := by grind
  constructor
  · intro h
    have h1 : w * d / (w + α) < 1 := by grind
    have h2 : w * d < 1 * (w + α) := (Rat.div_lt_iff hden).mp h1
    grind
  · intro h
    have h1 : w * d < 1 * (w + α) := by grind
    have h2 : w * d / (w + α) < 1 := (Rat.div_lt_iff hden).mpr h1
    grind

/-- With unit weights (the hub's d edges all weigh 1, so α = d − 1) a leaf edge is flat. -/
theorem kappaLeaf_unit (d : Rat) (hd : 0 < d) : kappaLeaf 1 (d - 1) d = 0 := by
  unfold kappaLeaf
  grind

/-- The counterexample: a hub whose parent edge weighs 10 and whose three leaf edges weigh 1 reads 9/13 on each leaf
edge (the other weight at the hub is 10 + 1 + 1 = 12, so W_x = 13; d_x = 4). -/
example : kappaLeaf 1 12 4 = 9 / 13 := by
  unfold kappaLeaf
  grind

/-- Gauss–Bonnet on the double star (u with m leaves, v with n, unit weights): the leaf edges are flat, the middle edge
is kappaE2 1 m n, and the total is 2 − 2Σε with ε = 1/(m + 1) on each of u's leaf edges and 1/(n + 1) on each of v's. -/
theorem double_star_total (m n : Rat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    kappaE2 1 m n + m * kappaLeaf 1 m (m + 1) + n * kappaLeaf 1 n (n + 1) = 2 - 2 * (m / (m + 1) + n / (n + 1)) := by
  have hd1 : 0 < (1 + m) * (1 + n) := Rat.mul_pos (by grind) (by grind)
  rw [kappaE2_one m n hm hn]
  unfold kappaLeaf
  grind

end
end Irl
