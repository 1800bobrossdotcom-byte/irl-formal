/-
The audit of IRL-008 (formal/targets/Audit/OP008.lean, written by a reader who hadn't seen the register's statement)
holds. The register's proof is redone here over any distance with five properties (`DistOK`: an edge is at least its
own length apart, x's other neighbours at least three edges from y's, a point no distance from itself, and the two
walks' explicit routes as upper bounds). The audit's distance, any function meeting the shortest-walk specification
on a tree whose simple paths are unique, has them: walks are erased to simple paths, and every edge is a bridge.
-/
import Irl
import «Targets»
import Solutions.OP008
import Audit.OP008

namespace IRL.AuditProofs.OP008
open IRL.Targets.OP008

section Core
variable {n : Nat} {w : Fin n → Fin n → Rat} {x y : Fin n} {Dv : Fin n → Fin n → Rat}

/-- What the closed form needs of a distance `Dv` around the edge x–y. -/
structure DistOK (w : Fin n → Fin n → Rat) (x y : Fin n) (Dv : Fin n → Fin n → Rat) : Prop where
  hw : Weighted n w
  hxy : 0 < w x y
  cut : ∀ p q, 0 < w p q → 1 / w p q ≤ Dv p q
  cut3 : ∀ z u, 0 < w x z → 0 < w y u → z ≠ y → u ≠ x → 1 / w z x + 1 / w x y + 1 / w y u ≤ Dv z u
  self : ∀ a, Dv a a ≤ 0
  edge : ∀ a b, 0 < w a b → Dv a b ≤ 1 / w a b
  three : ∀ a b, 0 < w x a → 0 < w y b → Dv a b ≤ 1 / w a x + 1 / w x y + 1 / w y b

/-- A plan's cost under the distance `Dv`. -/
def costD (Dv : Fin n → Fin n → Rat) (π : Fin n → Fin n → Rat) : Rat :=
  sumFin n (fun a => sumFin n (fun b => π a b * Dv a b))

/-- No neighbour of x is a neighbour of y. -/
theorem noTriD (hD : DistOK w x y Dv) (v : Fin n) (hx : 0 < w x v) (hy : 0 < w y v) : False := by
  have hsym := hD.hw.1
  have hloop := hD.hw.2.1
  have hvy : v ≠ y := fun e => by subst e; rw [hloop] at hy; exact Rat.lt_irrefl hy
  have hvx : v ≠ x := fun e => by subst e; rw [hloop] at hx; exact Rat.lt_irrefl hx
  have h3 := hD.cut3 v v hx hy hvy hvx
  have h0 := hD.self v
  have := one_div_pos hD.hxy; have := one_div_pos hy; have := one_div_pos (show 0 < w v x by rw [hsym]; exact hx)
  grind


theorem potPairD (hD : DistOK w x y Dv) (ε : Rat) (hε1 : -1 ≤ ε) (hε2 : ε ≤ 1)
    (a b : Fin n) (ha : 0 < w x a) (hb : 0 < w y b) :
    pot w x y ε b - pot w x y ε a ≤ Dv a b := by
  have hxy := hD.hxy
  have hsym := hD.hw.1
  have hloop := hD.hw.2.1
  have hk := one_div_pos hxy
  have hεk1 : ε / w x y ≤ 1 / w x y := by
    have := Rat.mul_nonneg (show (0 : Rat) ≤ 1 - ε by grind) (Rat.le_of_lt hk); grind
  have hεk2 : -(ε / w x y) ≤ 1 / w x y := by
    have := Rat.mul_nonneg (show (0 : Rat) ≤ 1 + ε by grind) (Rat.le_of_lt hk); grind
  have hxy' := ne_of_edge w hloop hxy
  have hax : a ≠ x := (ne_of_edge w hloop ha).symm
  have hby : b ≠ y := (ne_of_edge w hloop hb).symm
  by_cases hay : a = y
  · subst hay
    by_cases hbx : b = x
    · subst hbx
      have := hD.cut a b (by rw [hsym]; exact hxy)
      rw [hsym] at this
      simp only [pot, ↓reduceIte, hxy'.symm]
      grind
    · have hnx : ¬ 0 < w x b := fun h => noTriD hD b h hb
      have := hD.cut a b hb
      simp only [pot, ↓reduceIte, hbx, hby, hnx, hb, hxy'.symm]
      grind
  · by_cases hbx : b = x
    · subst hbx
      have := hD.cut a b (by rw [hsym]; exact ha)
      rw [hsym] at this
      simp only [pot, ↓reduceIte, hax, hay, ha]
      grind
    · have hnx : ¬ 0 < w x b := fun h => noTriD hD b h hb
      have := hD.cut3 a b ha hb hay hbx
      rw [hsym a x] at this
      simp only [pot, ↓reduceIte, hax, hay, ha, hbx, hby, hnx, hb]
      grind


theorem walkPotYD (hD : DistOK w x y Dv) (ε : Rat) (v : Fin n) :
    walk n w y v * pot w x y ε v =
      ε / (total n w y * w x y) * (w y v - w x y * (if v = x then 1 else 0)) +
        1 / total n w y * (if 0 < w y v ∧ v ≠ x then 1 else 0) := by
  have hw := hD.hw
  have hxy := hD.hxy
  have hsym := hw.1
  have hloop := hw.2.1
  have hxy' := ne_of_edge w hloop hxy
  have hW := total_pos w hw y x (by rw [hsym]; exact hxy)
  unfold walk
  by_cases hvx : v = x
  · subst hvx; simp only [pot, ↓reduceIte, hsym y v]; grind
  · by_cases hvy : v = y
    · subst hvy; simp only [pot, hvx, ↓reduceIte, hloop]; grind
    · by_cases hv : 0 < w y v
      · have hnx : ¬ 0 < w x v := fun h => noTriD hD v h hv
        simp only [pot, hvx, hvy, hv, hnx, ↓reduceIte]; grind
      · have : w y v = 0 := by have := hw.2.2 y v; grind
        simp only [pot, hvx, hvy, ↓reduceIte, this]; grind


/-- Weak duality: every plan costs at least the closed form. -/
theorem lowerD (hD : DistOK w x y Dv) (π : Fin n → Fin n → Rat)
    (hπ : IsPlan n w x y π) : closedW1 n w x y ≤ costD Dv π := by
  have hw := hD.hw
  have hxy := hD.hxy
  have hsym := hw.1
  have hnn := hw.2.2
  have hyx : 0 < w y x := by rw [hsym]; exact hxy
  have hWx := total_pos w hw x y hxy
  have hWy := total_pos w hw y x hyx
  obtain ⟨hπ0, hrow, hcol⟩ := hπ
  obtain ⟨ε, hε1, hε2, hεs⟩ := sign_exists (1 - w x y / total n w x - w x y / total n w y)
  have hrow0 : ∀ a b, ¬ 0 < w x a → π a b = 0 := by
    intro a b ha
    have hwa : w x a = 0 := by have := hnn x a; grind
    have h1 := hrow a
    unfold walk at h1; rw [hwa] at h1
    have h2 := sf_ge (π a) (hπ0 a) b
    have h3 := hπ0 a b
    grind
  have hcol0 : ∀ a b, ¬ 0 < w y b → π a b = 0 := by
    intro a b hb
    have hwb : w y b = 0 := by have := hnn y b; grind
    have h1 := hcol b
    unfold walk at h1; rw [hwb] at h1
    have h2 := sf_ge (fun a => π a b) (fun a => hπ0 a b) a
    have h3 := hπ0 a b
    grind
  have hterm : ∀ a b, π a b * (pot w x y ε b - pot w x y ε a) ≤ π a b * Dv a b := by
    intro a b
    by_cases ha : 0 < w x a
    · by_cases hb : 0 < w y b
      · exact Rat.mul_le_mul_of_nonneg_left (potPairD hD ε hε1 hε2 a b ha hb) (hπ0 a b)
      · rw [hcol0 a b hb]; grind
    · rw [hrow0 a b ha]; grind
  have hcost : sumFin n (fun a => sumFin n (fun b => π a b * (pot w x y ε b - pot w x y ε a))) ≤ costD Dv π := by
    unfold costD
    apply sf_le; intro a; apply sf_le; intro b; exact hterm a b
  have hsplit : sumFin n (fun a => sumFin n (fun b => π a b * (pot w x y ε b - pot w x y ε a))) =
      sumFin n (fun b => walk n w y b * pot w x y ε b) - sumFin n (fun a => walk n w x a * pot w x y ε a) := by
    have e1 : ∀ a, sumFin n (fun b => π a b * (pot w x y ε b - pot w x y ε a)) =
        sumFin n (fun b => π a b * pot w x y ε b) - pot w x y ε a * sumFin n (π a) := by
      intro a
      rw [← sf_mul, ← sf_sub]; apply sf_congr; intro b; grind
    rw [sf_congr _ _ e1, sf_sub, sf_comm]
    congr 1
    · apply sf_congr; intro b
      rw [← hcol b, Rat.mul_comm, ← sf_mul]; apply sf_congr; intro a; grind
    · apply sf_congr; intro a; rw [hrow a]; grind
  have hEx : sumFin n (fun a => walk n w x a * pot w x y ε a) =
      ε / total n w x - 1 / total n w x * ((degree n w x : Rat) - 1) := by
    rw [sf_congr _ _ (walk_pot_x w hw x y hxy ε), sf_sub, sf_mul, sf_mul, sf_single, count_others w x y hxy]
    grind
  have hEy : sumFin n (fun b => walk n w y b * pot w x y ε b) =
      ε / (total n w y * w x y) * (total n w y - w x y) + 1 / total n w y * ((degree n w y : Rat) - 1) := by
    rw [sf_congr _ _ (walkPotYD hD ε), sf_add, sf_mul, sf_mul, sf_sub, sf_mul, sf_single,
      count_others w y x hyx]
    unfold total; grind
  rw [hsplit, hEx, hEy] at hcost
  unfold closedW1
  simp only
  rw [← hεs, closed_identity ε (total n w x) (total n w y) (w x y) _ _ hWx hWy hxy]
  exact hcost


theorem bndGenD (x y a : Fin n) (D : Rat) (hW : 0 < total n w x)
    (hd : 0 < w x a → D ≤ 1 / w x a) :
    phi w x y a * D ≤ 1 / total n w x * chi w x y a := by
  unfold phi chi
  by_cases h : 0 < w x a ∧ a ≠ y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hd2 := hd h.1
    have hpos : 0 ≤ 1 * (w x a / total n w x) := by
      have := div_nonneg' (Rat.le_of_lt h.1) hW; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hd2 hpos
    have e : 1 * (w x a / total n w x) * (1 / w x a) = 1 / total n w x * 1 := by have := h.1; grind
    rw [e] at h2
    grind
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; grind


theorem bndMidD (hD : DistOK w x y Dv) (a b : Fin n) :
    phi w x y a * phi w y x b * Dv a b ≤
      chi w x y a * phi w y x b / total n w x + phi w x y a * phi w y x b / w x y +
        phi w x y a * chi w y x b / total n w y := by
  have hw := hD.hw
  have hxy := hD.hxy
  have hsym := hw.1
  have hloop := hw.2.1
  have hyx : 0 < w y x := by rw [hsym]; exact hxy
  have hWx := total_pos w hw x y hxy
  have hWy := total_pos w hw y x hyx
  unfold phi chi
  by_cases ha : 0 < w x a ∧ a ≠ y
  · by_cases hb : 0 < w y b ∧ b ≠ x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true hb)]
      have hax : a ≠ x := (ne_of_edge w hloop ha.1).symm
      have hxy' := ne_of_edge w hloop hxy
      have hn : 3 ≤ n := by
        have := a.isLt; have := x.isLt; have := y.isLt
        have h1 : a.val ≠ x.val := fun e => hax (Fin.ext e)
        have h2 : a.val ≠ y.val := fun e => ha.2 (Fin.ext e)
        have h3 : x.val ≠ y.val := fun e => hxy' (Fin.ext e)
        omega
      have hd2 := hD.three a b ha.1 hb.1
      rw [hsym a x] at hd2
      have hp : 0 ≤ 1 * (w x a / total n w x) * (1 * (w y b / total n w y)) := by
        have := div_nonneg' (Rat.le_of_lt ha.1) hWx
        have := div_nonneg' (Rat.le_of_lt hb.1) hWy
        have := Rat.mul_nonneg this (by assumption : 0 ≤ w x a / total n w x); grind
      exact alg_mid (w x a) (w y b) _ _ (w x y) (Dv a b) ha.1 hb.1 hWx hWy hxy (Rat.mul_le_mul_of_nonneg_left hd2 hp)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]; grind
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]; grind


theorem pInD (hD : DistOK w x y Dv) (a b : Fin n) :
    phi w x y a * dlt x b * Dv a b ≤ 1 / total n w x * (chi w x y a * dlt x b) := by
  have hxy := hD.hxy
  have hsym := hD.hw.1
  unfold dlt
  by_cases hb : b = x
  · subst hb; simp only [↓reduceIte]
    have := bndGenD (w := w) b y a (Dv a b) (total_pos w hD.hw b y hxy) (fun h => by
      have := hD.edge a b (by rw [hsym]; exact h); rw [hsym a b] at this; exact this)
    grind
  · simp only [hb, ↓reduceIte]; grind


theorem pOutD (hD : DistOK w x y Dv) (a b : Fin n) :
    dlt y a * phi w y x b * Dv a b ≤ 1 / total n w y * (dlt y a * chi w y x b) := by
  have hxy := hD.hxy
  have hsym := hD.hw.1
  unfold dlt
  by_cases ha : a = y
  · subst ha; simp only [↓reduceIte]
    have := bndGenD (w := w) a x b (Dv a b) (total_pos w hD.hw a x (by rw [hsym]; exact hxy)) (fun h => hD.edge a b h)
    grind
  · simp only [ha, ↓reduceIte]; grind


theorem pEdgeD (hD : DistOK w x y Dv) (a b : Fin n) :
    dlt y a * dlt x b * Dv a b ≤ 1 / w x y * (dlt y a * dlt x b) := by
  have hxy := hD.hxy
  have hsym := hD.hw.1
  unfold dlt
  by_cases ha : a = y
  · by_cases hb : b = x
    · subst ha; subst hb; simp only [↓reduceIte]
      have hd2 := hD.edge a b (by rw [hsym]; exact hxy)
      rw [hsym] at hd2; grind
    · simp only [hb, ↓reduceIte]; grind
  · simp only [ha, ↓reduceIte]; grind


/-- When the edge's own flow runs from x's side to y's (1 − w/W_x − w/W_y ≥ 0): x's other neighbours send x what y's
walk wants there and the rest on through, and y's share goes to y's other neighbours. -/
theorem planPosD (hD : DistOK w x y Dv)
    (hs : 0 ≤ 1 - w x y / total n w x - w x y / total n w y) :
    ∃ π, IsPlan n w x y π ∧ costD Dv π ≤ closedW1 n w x y := by
  have hw := hD.hw
  have hxy := hD.hxy
  have hsym := hw.1
  have hyx : 0 < w y x := by rw [hsym]; exact hxy
  have hWx := total_pos w hw x y hxy
  have hWy := total_pos w hw y x hyx
  have hφs := phi_sum w hw x y hxy
  have hψs := phi_sum w hw y x hyx
  rw [hsym y x] at hψs
  obtain ⟨α, hα⟩ : ∃ α, w x y / total n w x = α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, w x y / total n w y = β := ⟨_, rfl⟩
  rw [hα, hβ] at hs
  rw [hα] at hφs
  rw [hβ] at hψs
  have hα0 : 0 < α := by rw [← hα, Rat.div_def]; exact Rat.mul_pos hxy (Rat.inv_pos.mpr hWx)
  have hβ0 : 0 < β := by rw [← hβ, Rat.div_def]; exact Rat.mul_pos hxy (Rat.inv_pos.mpr hWy)
  have h1α : 0 < 1 - α := by grind
  have h1β : 0 < 1 - β := by grind
  have hk : 0 ≤ (1 - α - β) / ((1 - α) * (1 - β)) := div_nonneg' hs (Rat.mul_pos h1α h1β)
  have hcA : 0 ≤ β / (1 - α) := div_nonneg' (Rat.le_of_lt hβ0) h1α
  have hcB : 0 ≤ α / (1 - β) := div_nonneg' (Rat.le_of_lt hα0) h1β
  let A : Fin n → Rat := fun a => β / (1 - α) * phi w x y a
  let B : Fin n → Rat := fun a => (1 - α - β) / ((1 - α) * (1 - β)) * phi w x y a + α / (1 - β) * dlt y a
  refine ⟨fun a b => A a * dlt x b + B a * phi w y x b, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b
    have h1 := phi_nonneg w hw x y a hWx
    have h2 := phi_nonneg w hw y x b hWy
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg hcA h1) (dlt_nonneg x b)
    have h4 := Rat.mul_nonneg (Rat.mul_nonneg hk h1) h2
    have h5 := Rat.mul_nonneg (Rat.mul_nonneg hcB (dlt_nonneg y a)) h2
    simp only [A, B]; grind
  · intro a
    rw [plan_rows, hψs, walk_split w hw x y a, hα]
    simp only [A, B]; grind
  · intro b
    rw [plan_cols, walk_split w hw y x b, hsym y x, hβ]
    have eA : sumFin n A = β / (1 - α) * (1 - α) := by simp only [A]; rw [sf_mul, hφs]
    have eB : sumFin n B = (1 - α - β) / ((1 - α) * (1 - β)) * (1 - α) + α / (1 - β) * 1 := by
      simp only [B]; rw [sf_add, sf_mul, sf_mul, hφs, dlt_sum]
    rw [eA, eB]; exact alg_cols α β _ _ h1α h1β
  · unfold costD
    let c1 := β / (1 - α) / total n w x
    let c2 := (1 - α - β) / ((1 - α) * (1 - β)) / total n w x
    let c3 := (1 - α - β) / ((1 - α) * (1 - β)) / w x y
    let c4 := (1 - α - β) / ((1 - α) * (1 - β)) / total n w y
    let c5 := α / (1 - β) / total n w y
    have hterm : ∀ a b, (A a * dlt x b + B a * phi w y x b) * Dv a b ≤
        c1 * (chi w x y a * dlt x b) + c2 * (chi w x y a * phi w y x b) + c3 * (phi w x y a * phi w y x b) +
          c4 * (phi w x y a * chi w y x b) + c5 * (dlt y a * chi w y x b) := by
      intro a b
      have q1 := Rat.mul_le_mul_of_nonneg_left (pInD hD a b) hcA
      have q2 := Rat.mul_le_mul_of_nonneg_left (bndMidD hD a b) hk
      have q3 := Rat.mul_le_mul_of_nonneg_left (pOutD hD a b) hcB
      simp only [A, B, c1, c2, c3, c4, c5]
      grind
    refine Rat.le_trans (sf_le _ _ (fun a => sf_le _ _ (fun b => hterm a b))) ?_
    simp only [sf2_add, sf2_prod]
    rw [chi_sum w x y hxy, chi_sum w y x hyx, dlt_sum, dlt_sum, hφs, hψs]
    unfold closedW1
    simp only
    rw [hα, hβ]
    have hmax : max (1 - α - β) (-(1 - α - β)) = 1 - α - β := by rw [Rat.max_def]; split <;> grind
    rw [hmax]
    simp only [c1, c2, c3, c4, c5]
    rw [alg_cost_pos α β _ _ _ _ _ h1α h1β hWx hWy hxy]
    exact Rat.le_refl


/-- When it runs the other way: x's other neighbours all go to x, y sends x the rest of what x needs, and y's
other neighbours get the remainder of y's share. -/
theorem planNegD (hD : DistOK w x y Dv)
    (hs : 1 - w x y / total n w x - w x y / total n w y < 0) :
    ∃ π, IsPlan n w x y π ∧ costD Dv π ≤ closedW1 n w x y := by
  have hw := hD.hw
  have hxy := hD.hxy
  have hsym := hw.1
  have hyx : 0 < w y x := by rw [hsym]; exact hxy
  have hWx := total_pos w hw x y hxy
  have hWy := total_pos w hw y x hyx
  have hφs := phi_sum w hw x y hxy
  have hψs := phi_sum w hw y x hyx
  rw [hsym y x] at hψs
  obtain ⟨α, hα⟩ : ∃ α, w x y / total n w x = α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, w x y / total n w y = β := ⟨_, rfl⟩
  rw [hα, hβ] at hs
  rw [hα] at hφs
  rw [hβ] at hψs
  let A : Fin n → Rat := fun a => phi w x y a + (-(1 - α - β)) * dlt y a
  let B : Fin n → Rat := fun a => dlt y a
  refine ⟨fun a b => A a * dlt x b + B a * phi w y x b, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b
    have h1 := phi_nonneg w hw x y a hWx
    have h2 := phi_nonneg w hw y x b hWy
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ -(1 - α - β) by grind) (dlt_nonneg y a)) (dlt_nonneg x b)
    have h4 := Rat.mul_nonneg h1 (dlt_nonneg x b)
    have h5 := Rat.mul_nonneg (dlt_nonneg y a) h2
    simp only [A, B]; grind
  · intro a
    rw [plan_rows, hψs, walk_split w hw x y a, hα]
    simp only [A, B]; grind
  · intro b
    rw [plan_cols, walk_split w hw y x b, hsym y x, hβ]
    have eA : sumFin n A = (1 - α) + (-(1 - α - β)) * 1 := by
      simp only [A]; rw [sf_add, sf_mul, hφs, dlt_sum]
    have eB : sumFin n B = 1 := dlt_sum y
    rw [eA, eB]; grind
  · unfold costD
    have hterm : ∀ a b, (A a * dlt x b + B a * phi w y x b) * Dv a b ≤
        1 / total n w x * (chi w x y a * dlt x b) + (-(1 - α - β)) / w x y * (dlt y a * dlt x b) +
          1 / total n w y * (dlt y a * chi w y x b) := by
      intro a b
      have q1 := pInD hD a b
      have q2 := Rat.mul_le_mul_of_nonneg_left (pEdgeD hD a b) (show 0 ≤ -(1 - α - β) by grind)
      have q3 := pOutD hD a b
      simp only [A, B]
      grind
    refine Rat.le_trans (sf_le _ _ (fun a => sf_le _ _ (fun b => hterm a b))) ?_
    simp only [sf2_add, sf2_prod]
    rw [chi_sum w x y hxy, chi_sum w y x hyx, dlt_sum, dlt_sum]
    unfold closedW1
    simp only
    rw [hα, hβ]
    have hmax : max (1 - α - β) (-(1 - α - β)) = -(1 - α - β) := by rw [Rat.max_def]; split <;> grind
    rw [hmax]
    grind

/-- The closed form for any distance with the five properties. -/
theorem closedD (hD : DistOK w x y Dv) :
    (∀ π, IsPlan n w x y π → closedW1 n w x y ≤ costD Dv π) ∧
      (∃ π, IsPlan n w x y π ∧ costD Dv π = closedW1 n w x y) := by
  refine ⟨fun π hπ => lowerD hD π hπ, ?_⟩
  obtain ⟨π, hπ, hle⟩ : ∃ π, IsPlan n w x y π ∧ costD Dv π ≤ closedW1 n w x y := by
    by_cases hs : 0 ≤ 1 - w x y / total n w x - w x y / total n w y
    · exact planPosD hD hs
    · exact planNegD hD (by grind)
  exact ⟨π, hπ, Rat.le_antisymm hle (lowerD hD π hπ)⟩

end Core

/-! ## Walks, and erasing their loops -/

section Walks
variable {α : Type}

/-- A walk whose every step satisfies `R`. -/
def WalkR (R : α → α → Prop) : List α → Prop
  | [] => False
  | [_] => True
  | a :: b :: rest => R a b ∧ WalkR R (b :: rest)

theorem walkR_mono {R R' : α → α → Prop} (h : ∀ a b, R a b → R' a b) : ∀ l, WalkR R l → WalkR R' l
  | [], hl => hl
  | [_], _ => trivial
  | a :: b :: rest, hl => ⟨h a b hl.1, walkR_mono h (b :: rest) hl.2⟩

theorem walkR_tail {R : α → α → Prop} (c : α) : ∀ l, WalkR R (c :: l) → l ≠ [] → WalkR R l
  | [], _, hne => absurd rfl hne
  | _ :: _, hl, _ => hl.2

theorem walkR_suffix {R : α → α → Prop} : ∀ (t s : List α), WalkR R (t ++ s) → s ≠ [] → WalkR R s
  | [], _, h, _ => h
  | c :: t, s, h, hs => walkR_suffix t s (walkR_tail c (t ++ s) h (by simp [hs])) hs

theorem walkR_snoc {R : α → α → Prop} (b : α) : ∀ (l : List α) (c : α), WalkR R l → l.getLast? = some c → R c b →
    WalkR R (l ++ [b])
  | [], _, h, _, _ => absurd h id
  | [a], c, _, hl, hr => by simp at hl; subst hl; exact ⟨hr, trivial⟩
  | a :: d :: rest, c, h, hl, hr => by
    refine ⟨h.1, ?_⟩
    have := walkR_snoc b (d :: rest) c h.2 (by simpa using hl) hr
    simpa using this

theorem getLast?_suffix (t s : List α) (hs : s ≠ []) : (t ++ s).getLast? = s.getLast? := by
  rw [List.getLast?_append]
  cases h : s.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hs
  | some v => rfl

variable [DecidableEq α]

theorem dropWhile_head (a : α) : ∀ r : List α, a ∈ r → (r.dropWhile (fun v => v != a)).head? = some a
  | [], h => by simp at h
  | b :: r, h => by
    by_cases hb : b = a
    · subst hb; simp
    · have : a ∈ r := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      simp only [List.dropWhile_cons, bne_iff_ne, ne_eq, hb, not_false_eq_true, ↓reduceIte]
      exact dropWhile_head a r this

/-- Erase a walk's loops: the simple path it contains between the same two ends. -/
def erase : List α → List α
  | [] => []
  | a :: rest => if a ∈ erase rest then (erase rest).dropWhile (fun v => v != a) else a :: erase rest

theorem erase_ends : ∀ l : List α, l ≠ [] →
    erase l ≠ [] ∧ (erase l).head? = l.head? ∧ (erase l).getLast? = l.getLast?
  | [], h => absurd rfl h
  | [a], _ => by simp [erase]
  | a :: b :: rest, _ => by
    obtain ⟨h1, h2, h3⟩ := erase_ends (b :: rest) (by simp)
    unfold erase
    split
    · rename_i hmem
      obtain ⟨t, ht⟩ := List.dropWhile_suffix (l := erase (b :: rest)) (fun v => v != a)
      have hhead := dropWhile_head a _ hmem
      have hne : (erase (b :: rest)).dropWhile (fun v => v != a) ≠ [] := by
        intro e; rw [e] at hhead; simp at hhead
      refine ⟨hne, by rw [hhead]; rfl, ?_⟩
      rw [← getLast?_suffix t _ hne, ht, h3, List.getLast?_cons_cons]
    · refine ⟨by simp, rfl, ?_⟩
      obtain ⟨c, r, hcr⟩ : ∃ c r, erase (b :: rest) = c :: r := by
        cases e : erase (b :: rest) with
        | nil => exact absurd e h1
        | cons c r => exact ⟨c, r, rfl⟩
      rw [hcr, List.getLast?_cons_cons, ← hcr, h3, List.getLast?_cons_cons]

theorem erase_nodup : ∀ l : List α, (erase l).Nodup
  | [] => List.nodup_nil
  | a :: rest => by
    have ih := erase_nodup rest
    unfold erase
    split
    · exact List.Nodup.sublist (List.dropWhile_suffix _).sublist ih
    · rename_i hmem
      exact List.nodup_cons.mpr ⟨hmem, ih⟩

theorem erase_walk {R : α → α → Prop} : ∀ l : List α, WalkR R l → WalkR R (erase l)
  | [], h => h
  | [a], _ => by simp [erase, WalkR]
  | a :: b :: rest, h => by
    have ih := erase_walk (b :: rest) h.2
    obtain ⟨h1, h2, _⟩ := erase_ends (b :: rest) (by simp)
    unfold erase
    split
    · obtain ⟨t, ht⟩ := List.dropWhile_suffix (l := erase (b :: rest)) (fun v => v != a)
      rename_i hmem
      have hhead := dropWhile_head a _ hmem
      have hne : (erase (b :: rest)).dropWhile (fun v => v != a) ≠ [] := by
        intro e; rw [e] at hhead; simp at hhead
      rw [← ht] at ih
      exact walkR_suffix t _ ih hne
    · cases e : erase (b :: rest) with
      | nil => exact absurd e h1
      | cons c r =>
        rw [e] at h2 ih
        simp at h2
        subst h2
        exact ⟨h.1, ih⟩

end Walks

/-! ## The audit's tree: every edge a bridge, and its distance has the five properties -/

section Tree
variable {n : Nat}

theorem isWalk_iff (G : IRL.Audit.OP008.WGraph n) : ∀ l, G.IsWalk l ↔ WalkR G.Adj l
  | [] => by simp [IRL.Audit.OP008.WGraph.IsWalk, WalkR]
  | [_] => by simp [IRL.Audit.OP008.WGraph.IsWalk, WalkR]
  | a :: b :: rest => by simp only [IRL.Audit.OP008.WGraph.IsWalk, WalkR, isWalk_iff G (b :: rest)]

/-- A potential that climbs no edge faster than its length climbs no walk faster than the walk's length. -/
theorem telescope (G : IRL.Audit.OP008.WGraph n) (g : Fin n → Rat)
    (hg : ∀ c b, G.Adj c b → g b - g c ≤ 1 / G.w c b) :
    ∀ (l : List (Fin n)) (a b : Fin n), WalkR G.Adj l → l.head? = some a → l.getLast? = some b → g b - g a ≤ G.len l
  | [], _, _, h, _, _ => absurd h id
  | [c], a, b, _, ha, hb => by
    simp at ha hb; subst ha; subst hb; simp [IRL.Audit.OP008.WGraph.len]; grind
  | c :: d :: rest, a, b, h, ha, hb => by
    simp at ha; subst ha
    have ih := telescope G g hg (d :: rest) d b h.2 rfl (by simpa using hb)
    have := hg c d h.1
    simp only [IRL.Audit.OP008.WGraph.len]; grind

/-- In a tree whose simple paths are unique, every edge is a bridge. -/
theorem bridgeA (G : IRL.Audit.OP008.WGraph n) (ht : G.IsTree) (p q : Fin n) (hpq : 0 < G.w p q) :
    ∃ S : Fin n → Bool, S q = true ∧ S p = false ∧
      ∀ c b, 0 < G.w c b → ¬((c = p ∧ b = q) ∨ (c = q ∧ b = p)) → S c = S b := by
  classical
  let R : Fin n → Fin n → Prop := fun c b => G.Adj c b ∧ ¬((c = p ∧ b = q) ∨ (c = q ∧ b = p))
  let Reach : Fin n → Prop := fun v => ∃ l, WalkR R l ∧ l.head? = some q ∧ l.getLast? = some v
  have hstep : ∀ c b, Reach c → R c b → Reach b := by
    rintro c b ⟨l, hl, hh, hlast⟩ hr
    refine ⟨l ++ [b], walkR_snoc b l c hl hlast hr, ?_, by simp⟩
    cases l with
    | nil => simp at hh
    | cons e l => simpa using hh
  refine ⟨fun v => decide (Reach v), ?_, ?_, ?_⟩
  · simp only [decide_eq_true_eq]; exact ⟨[q], trivial, rfl, rfl⟩
  · simp only [decide_eq_false_iff_not]
    rintro ⟨l, hl, hh, hlast⟩
    have hne : l ≠ [] := by intro e; subst e; simp at hh
    obtain ⟨-, h2, h3⟩ := erase_ends l hne
    have hw := erase_walk l hl
    have hqp : q ≠ p := fun e => by subst e; have := G.noLoop q; grind
    have hqpw : 0 < G.w q p := by rw [G.symm]; exact hpq
    have heq := ht.2 q p (erase l) [q, p]
      ⟨(isWalk_iff G _).mpr (walkR_mono (fun a b h => h.1) _ hw), by rw [h2, hh], by rw [h3, hlast]⟩
      ⟨(isWalk_iff G _).mpr ⟨hqpw, trivial⟩, rfl, rfl⟩
      (erase_nodup l) (by simp [hqp])
    rw [heq] at hw
    exact hw.1.2 (Or.inr ⟨rfl, rfl⟩)
  · intro c b hcb hn
    have hn' : ¬((b = p ∧ c = q) ∨ (b = q ∧ c = p)) := by grind
    have hbc : 0 < G.w b c := by rw [G.symm]; exact hcb
    simp only [decide_eq_decide]
    exact ⟨fun h => hstep c b h ⟨hcb, hn⟩, fun h => hstep b c h ⟨hbc, hn'⟩⟩

/-- The audit's distance, on its tree, has the five properties. -/
theorem distOK (G : IRL.Audit.OP008.WGraph n) (ht : G.IsTree) (dist : Fin n → Fin n → Rat)
    (hd : ∀ a b, G.IsDist a b (dist a b)) (x y : Fin n) (hxy : 0 < G.w x y) : DistOK G.w x y dist := by
  have hsym := G.symm
  have walkOf : ∀ a b, (∃ l, WalkR G.Adj l ∧ l.head? = some a ∧ l.getLast? = some b ∧ G.len l = dist a b) := by
    intro a b
    obtain ⟨⟨l, ⟨hl, hh, hlast⟩, hlen⟩, -⟩ := hd a b
    exact ⟨l, (isWalk_iff G l).mp hl, hh, hlast, hlen⟩
  have upper : ∀ a b l, WalkR G.Adj l → l.head? = some a → l.getLast? = some b → dist a b ≤ G.len l := by
    intro a b l hl hh hlast
    exact (hd a b).2 l ⟨(isWalk_iff G l).mpr hl, hh, hlast⟩
  refine ⟨⟨G.symm, G.noLoop, G.nonneg⟩, hxy, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    obtain ⟨S, hq, hp, hS⟩ := bridgeA G ht p q hpq
    let g : Fin n → Rat := fun v => if S v then 1 / G.w p q else 0
    have hg : ∀ c b, G.Adj c b → g b - g c ≤ 1 / G.w c b := by
      intro c b hcb
      have h1 := cut_step G.w G.symm p q hpq S hS c b hcb
      have h2 := one_div_pos (show 0 < G.w c b from hcb)
      simp only [g]; split at h1 <;> grind
    obtain ⟨l, hl, hh, hlast, hlen⟩ := walkOf p q
    have := telescope G g hg l p q hl hh hlast
    simp [g, hq, hp] at this
    rw [← hlen]; grind
  · intro z u hxz hyu hzy hux
    have hloop := G.noLoop
    have hzx : 0 < G.w z x := by rw [hsym]; exact hxz
    have hxy' := ne_of_edge G.w hloop hxy
    have hzx' := ne_of_edge G.w hloop hzx
    have hyu' := ne_of_edge G.w hloop hyu
    obtain ⟨S1, h1q, h1p, hS1⟩ := bridgeA G ht z x hzx
    obtain ⟨S2, h2q, h2p, hS2⟩ := bridgeA G ht x y hxy
    obtain ⟨S3, h3q, h3p, hS3⟩ := bridgeA G ht y u hyu
    let g : Fin n → Rat := fun v =>
      (if S1 v then 1 / G.w z x else 0) + (if S2 v then 1 / G.w x y else 0) + (if S3 v then 1 / G.w y u else 0)
    have hg : ∀ c b, G.Adj c b → g b - g c ≤ 1 / G.w c b := by
      intro c b hcb
      have c1 := cut_step G.w hsym z x hzx S1 hS1 c b hcb
      have c2 := cut_step G.w hsym x y hxy S2 hS2 c b hcb
      have c3 := cut_step G.w hsym y u hyu S3 hS3 c b hcb
      have pos := one_div_pos (show 0 < G.w c b from hcb)
      simp only [g]
      split at c1 <;> split at c2 <;> split at c3 <;> grind
    have e1y : S1 y = true := by rw [← hS1 x y hxy (by grind)]; exact h1q
    have e1u : S1 u = true := by rw [← hS1 y u hyu (by grind)]; exact e1y
    have e2z : S2 z = false := by rw [hS2 z x hzx (by grind)]; exact h2p
    have e2u : S2 u = true := by rw [← hS2 y u hyu (by grind)]; exact h2q
    have e3x : S3 x = false := by rw [hS3 x y hxy (by grind)]; exact h3p
    have e3z : S3 z = false := by rw [hS3 z x hzx (by grind)]; exact e3x
    obtain ⟨l, hl, hh, hlast, hlen⟩ := walkOf z u
    have := telescope G g hg l z u hl hh hlast
    simp [g, h1p, e1u, e2z, e2u, e3z, h3q] at this
    rw [← hlen]; grind
  · intro a
    have := upper a a [a] trivial rfl rfl
    simp [IRL.Audit.OP008.WGraph.len] at this
    exact this
  · intro a b hab
    have := upper a b [a, b] ⟨hab, trivial⟩ rfl rfl
    simp only [IRL.Audit.OP008.WGraph.len] at this
    grind
  · intro a b hxa hyb
    have hax : 0 < G.w a x := by rw [hsym]; exact hxa
    have := upper a b [a, x, y, b] ⟨hax, hxy, hyb, trivial⟩ rfl rfl
    simp only [IRL.Audit.OP008.WGraph.len] at this
    grind

/-! ## The audit's definitions are the register's -/

theorem sumFin_eq (f : Fin n → Rat) : IRL.Audit.OP008.sumFin f = IRL.Targets.OP008.sumFin n f := by
  unfold IRL.Audit.OP008.sumFin IRL.Targets.OP008.sumFin
  suffices h : ∀ (l : List Rat) (acc : Rat), l.foldl (· + ·) acc = acc + l.sum by rw [h]; grind
  intro l
  induction l with
  | nil => intro acc; simp only [List.foldl_nil, List.sum_nil]; grind
  | cons v l ih => intro acc; simp only [List.foldl_cons, List.sum_cons, ih]; grind

theorem total_eq (G : IRL.Audit.OP008.WGraph n) (x : Fin n) : G.total x = total n G.w x := by
  unfold IRL.Audit.OP008.WGraph.total total; rw [sumFin_eq]

theorem walk_eq (G : IRL.Audit.OP008.WGraph n) (x z : Fin n) : G.walk x z = walk n G.w x z := by
  unfold IRL.Audit.OP008.WGraph.walk walk; rw [total_eq]

theorem absRat_eq (q : Rat) : IRL.Audit.OP008.absRat q = max q (-q) := by
  unfold IRL.Audit.OP008.absRat; rw [Rat.max_def]; split <;> split <;> grind

theorem closedForm_eq (G : IRL.Audit.OP008.WGraph n) (x y : Fin n) :
    IRL.Audit.OP008.closedForm G x y = closedW1 n G.w x y := by
  unfold IRL.Audit.OP008.closedForm closedW1
  simp only [total_eq, absRat_eq]
  rfl

theorem isPlan_iff (G : IRL.Audit.OP008.WGraph n) (x y : Fin n) (π : Fin n → Fin n → Rat) :
    IRL.Audit.OP008.IsPlan G x y π ↔ IRL.Targets.OP008.IsPlan n G.w x y π := by
  unfold IRL.Audit.OP008.IsPlan IRL.Targets.OP008.IsPlan
  simp only [sumFin_eq, walk_eq]

theorem planCost_eq (dist π : Fin n → Fin n → Rat) : IRL.Audit.OP008.planCost dist π = costD dist π := by
  unfold IRL.Audit.OP008.planCost costD
  simp only [sumFin_eq]

end Tree

/-- The audit's statement of IRL-008 holds. -/
theorem holds : IRL.Audit.OP008.Statement := by
  intro n G dist ht hd x y hxy
  have hD := distOK G ht dist hd x y hxy
  obtain ⟨hlow, π, hπ, hc⟩ := closedD hD
  rw [closedForm_eq]
  refine ⟨fun π' hπ' => ?_, π, (isPlan_iff G x y π).mpr hπ, ?_⟩
  · rw [planCost_eq]; exact hlow π' ((isPlan_iff G x y π').mp hπ')
  · rw [planCost_eq]; exact hc

end IRL.AuditProofs.OP008

#print axioms IRL.AuditProofs.OP008.holds
