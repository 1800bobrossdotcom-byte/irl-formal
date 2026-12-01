/-
IRL-008 solved: on every edge x–y of every finite weighted tree, the cheapest plan moving the walk at x onto the walk
at y costs exactly (d_x − 1)/W_x + (d_y − 1)/W_y + |1 − w/W_x − w/W_y| / w (docs/open-problems.md#irl-008), so
κ(x, y) = 1 − w · W₁ in closed form.

A. Bellman–Ford's rounds, as curvature.js runs them: a potential that climbs no edge faster than its length stays
   below every distance (D_ge), a walk of k edges bounds round k (D_step), and a finite distance is a walk (D_reach).
B. A tree's edges are bridges (bridge). If the graph stayed connected without the edge p–q, each vertex but one would
   have a parent one step nearer the root; those n − 1 edges and p–q make n, one more than a tree has (count_ge).
C. The lower bound, by weak duality: a potential on the two walks' supports (pot), with every pair between them as far
   apart as it needs to be, by one bridge's sides (dist_cut) or three (dist_cut3), and a triangle ruled out.
D. The upper bound: a plan for each sign of 1 − w/W_x − w/W_y (plan_pos, plan_neg) whose cost is at most the closed
   form, so exactly it.
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP008

/-! ## A. The path metric: Bellman–Ford's rounds -/

section BF
variable {n : Nat} (w : Fin n → Fin n → Rat)

/-- Round k of curvature.js `distances`. -/
def D (k : Nat) : Fin n → Fin n → Option Rat :=
  Nat.repeat (relax n w) k (fun a b => if a = b then some 0 else none)

theorem D_zero : D w 0 = (fun a b => if a = b then some 0 else none) := rfl
theorem D_succ (k : Nat) : D w (k + 1) = relax n w (D w k) := rfl
theorem dist_eq : dist n w = D w n := rfl

/-- What a fold of `minOpt` keeps: anything every value it meets keeps. -/
theorem foldl_keep {β : Type} (P : Option Rat → Prop) (f : Option Rat → β → Option Rat)
    (hstep : ∀ acc c, P acc → P (f acc c)) : ∀ (l : List β) acc, P acc → P (l.foldl f acc)
  | [], _, h => h
  | c :: l, acc, h => foldl_keep P f hstep l (f acc c) (hstep acc c h)

/-- Every value an option holds has property P. -/
def Each (P : Rat → Prop) (o : Option Rat) : Prop := ∀ v, o = some v → P v

theorem Each_minOpt (P : Rat → Prop) (a b : Option Rat) (ha : Each P a) (hb : Each P b) :
    Each P (minOpt a b) := by
  intro v hv
  cases a <;> cases b <;> simp [minOpt] at hv
  · exact hb v (congrArg some hv)
  · exact ha v (congrArg some hv)
  · rename_i a b
    rw [← hv]
    by_cases h : a ≤ b
    · simp only [Rat.min_def, h, ↓reduceIte]; exact ha a rfl
    · simp only [Rat.min_def, h, ↓reduceIte]; exact hb b rfl

/-- Lower bounds: a potential that climbs no edge faster than its length is below every distance. -/
theorem D_ge (g : Fin n → Rat) (hg : ∀ c b, 0 < w c b → g b - g c ≤ 1 / w c b) :
    ∀ k a b, Each (fun v => g b - g a ≤ v) (D w k a b) := by
  intro k
  induction k with
  | zero =>
    intro a b v hv
    rw [D_zero] at hv
    by_cases h : a = b
    · subst h; simp at hv; subst hv; grind
    · simp [h] at hv
  | succ k ih =>
    intro a b
    rw [D_succ]
    unfold relax
    apply foldl_keep (Each (fun v => g b - g a ≤ v)) _ _ _ _ (ih a b)
    intro acc c hacc
    apply Each_minOpt _ _ _ hacc
    intro v hv
    by_cases hw : 0 < w c b
    · simp only [hw, ↓reduceIte] at hv
      cases hd : D w k a c with
      | none => rw [hd] at hv; simp at hv
      | some u =>
        rw [hd] at hv; simp at hv
        have h1 := ih a c u hd
        have h2 := hg c b hw
        grind
    · simp only [hw, ↓reduceIte] at hv; simp at hv

/-- An option holding a value at most L. -/
def AtMost (L : Rat) (o : Option Rat) : Prop := ∃ v, o = some v ∧ v ≤ L

theorem AtMost_minOpt_left (L : Rat) (a b : Option Rat) (ha : AtMost L a) : AtMost L (minOpt a b) := by
  obtain ⟨v, rfl, hv⟩ := ha
  cases b with
  | none => exact ⟨v, rfl, hv⟩
  | some u => exact ⟨min v u, rfl, by rw [Rat.min_def]; split <;> grind⟩

theorem AtMost_minOpt_right (L : Rat) (a b : Option Rat) (hb : AtMost L b) : AtMost L (minOpt a b) := by
  obtain ⟨v, rfl, hv⟩ := hb
  cases a with
  | none => exact ⟨v, rfl, hv⟩
  | some u => exact ⟨min u v, rfl, by rw [Rat.min_def]; split <;> grind⟩

theorem foldl_meets {β : Type} (L : Rat) (f : Option Rat → β → Option Rat)
    (hkeep : ∀ acc c, AtMost L acc → AtMost L (f acc c)) (c : β) (hc : ∀ acc, AtMost L (f acc c)) :
    ∀ (l : List β) acc, c ∈ l → AtMost L (l.foldl f acc)
  | [], _, h => by simp at h
  | d :: l, acc, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact foldl_keep (AtMost L) f hkeep l _ (hc acc)
    · exact foldl_meets L f hkeep c hc l _ h

/-- Another round never lengthens a distance. -/
theorem D_mono (k : Nat) (a b : Fin n) (L : Rat) (h : AtMost L (D w k a b)) : AtMost L (D w (k + 1) a b) := by
  rw [D_succ]; unfold relax
  exact foldl_keep (AtMost L) _ (fun acc c hacc => AtMost_minOpt_left L _ _ hacc) _ _ h

theorem D_mono_le (k j : Nat) (hkj : k ≤ j) (a b : Fin n) (L : Rat) (h : AtMost L (D w k a b)) :
    AtMost L (D w j a b) := by
  induction j with
  | zero => have : k = 0 := by omega
            subst this; exact h
  | succ j ih =>
    by_cases hk : k = j + 1
    · subst hk; exact h
    · exact D_mono w j a b L (ih (by omega))

/-- One more edge: a walk to c, then the edge c–b. -/
theorem D_step (k : Nat) (a c b : Fin n) (L : Rat) (h : AtMost L (D w k a c)) (hw : 0 < w c b) :
    AtMost (L + 1 / w c b) (D w (k + 1) a b) := by
  rw [D_succ]; unfold relax
  apply foldl_meets (L + 1 / w c b) _ (fun acc c hacc => AtMost_minOpt_left _ _ _ hacc) c
  · intro acc
    apply AtMost_minOpt_right
    simp only [hw, ↓reduceIte]
    obtain ⟨v, hv, hvL⟩ := h
    rw [hv]
    exact ⟨v + 1 / w c b, rfl, by grind⟩
  · exact List.mem_finRange c

theorem D_self (a : Fin n) : AtMost 0 (D w 0 a a) := ⟨0, by simp [D_zero], by grind⟩

/-- Reachable from r along edges of positive weight. -/
inductive Reach (r : Fin n) : Fin n → Prop
  | refl : Reach r r
  | step {c b : Fin n} : Reach r c → 0 < w c b → Reach r b

/-- A finite distance is a walk. -/
theorem D_reach : ∀ k (a b : Fin n), (D w k a b).isSome → Reach w a b := by
  intro k
  induction k with
  | zero =>
    intro a b h
    rw [D_zero] at h
    by_cases hab : a = b
    · subst hab; exact Reach.refl
    · simp [hab] at h
  | succ k ih =>
    intro a b h
    rw [D_succ] at h; unfold relax at h
    have key : ∀ (l : List (Fin n)) acc, ((acc.isSome → Reach w a b)) →
        ((l.foldl (fun acc c => minOpt acc (if 0 < w c b then (D w k a c).map (· + 1 / w c b) else none)) acc).isSome
          → Reach w a b) := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons c l ihl =>
        intro acc hacc
        apply ihl
        intro hs
        cases acc with
        | some u => exact hacc rfl
        | none =>
          simp [minOpt] at hs
          by_cases hw : 0 < w c b
          · simp only [hw, ↓reduceIte] at hs
            exact Reach.step (ih a c (by simpa using hs)) hw
          · simp only [hw, ↓reduceIte] at hs; simp at hs
    exact key _ _ (fun hs => ih a b hs) h

end BF

/-! ## B. A tree's edges are bridges -/

section Tree
variable {n : Nat}

/-- The pairs a < b joined by an edge: what `edgeCount` counts. -/
def pairs (w : Fin n → Fin n → Rat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap
    (fun a => ((List.finRange n).filter (fun b => decide (a < b ∧ 0 < w a b))).map (fun b => (a, b)))

theorem pairs_length (w : Fin n → Fin n → Rat) : (pairs w).length = edgeCount n w := by
  unfold pairs edgeCount
  rw [List.length_flatMap, List.length_flatMap]
  simp only [List.length_map]

theorem mem_pairs (w : Fin n → Fin n → Rat) (a b : Fin n) : (a, b) ∈ pairs w ↔ a < b ∧ 0 < w a b := by
  simp [pairs, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange]

/-- Reached from r within k steps. -/
def Within (w : Fin n → Fin n → Rat) (r : Fin n) : Nat → Fin n → Prop
  | 0, v => v = r
  | k + 1, v => Within w r k v ∨ ∃ c, Within w r k c ∧ 0 < w c v

theorem within_mono (w : Fin n → Fin n → Rat) (r : Fin n) (v : Fin n) :
    ∀ j k, j ≤ k → Within w r j v → Within w r k v := by
  intro j k hjk h
  induction k with
  | zero => have : j = 0 := by omega
            subst this; exact h
  | succ k ih =>
    by_cases hj : j = k + 1
    · subst hj; exact h
    · exact Or.inl (ih (by omega))

theorem reach_within (w : Fin n → Fin n → Rat) (r v : Fin n) (h : Reach w r v) : ∃ k, Within w r k v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ hcb ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Or.inr ⟨_, hk, hcb⟩⟩

theorem within_min (w : Fin n → Fin n → Rat) (r v : Fin n) :
    ∀ k, Within w r k v → ∃ m, Within w r m v ∧ ∀ j < m, ¬ Within w r j v := by
  intro k
  induction k with
  | zero => intro h; exact ⟨0, h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro h
    by_cases hk : Within w r k v
    · exact ih hk
    · refine ⟨k + 1, h, fun j hj hjv => hk (within_mono w r v j k (by omega) hjv)⟩

/-- A list with no repeats keeps none under a map that's one-to-one on it. -/
theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ l : List α, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hl, hf => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj f l hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have := hf a (List.mem_cons_self) b (List.mem_cons_of_mem _ hb) hfb.symm
    subst this; exact hl.1 hb

theorem fin_lt_of_not_lt {a b : Fin n} (h : ¬ a < b) (hne : a ≠ b) : b < a := by
  rw [Fin.lt_def] at *
  have : a.val ≠ b.val := fun h' => hne (Fin.ext h')
  omega

/-- The unordered pair as `pairs` lists it. -/
def norm2 (a b : Fin n) : Fin n × Fin n := if a < b then (a, b) else (b, a)

theorem norm2_eq {a b c d : Fin n} (h : norm2 a b = norm2 c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold norm2 at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> grind

theorem norm2_mem (w : Fin n → Fin n → Rat) (hsym : ∀ a b, w a b = w b a) (hloop : ∀ a, w a a = 0)
    (a b : Fin n) (h : 0 < w a b) : norm2 a b ∈ pairs w := by
  have hne : a ≠ b := fun e => by subst e; rw [hloop] at h; exact Rat.lt_irrefl h
  unfold norm2
  split
  · exact (mem_pairs w a b).mpr ⟨by assumption, h⟩
  · rename_i hlt
    exact (mem_pairs w b a).mpr ⟨fin_lt_of_not_lt hlt hne, by rw [hsym]; exact h⟩

/-- A graph still connected with the edge p–q taken away has at least n edges. -/
theorem count_ge (w w' : Fin n → Fin n → Rat) (hsym : ∀ a b, w a b = w b a) (hloop : ∀ a, w a a = 0)
    (hsub : ∀ a b, 0 < w' a b → 0 < w a b) (p q : Fin n) (hpq : 0 < w p q)
    (hcut1 : w' p q = 0) (hcut2 : w' q p = 0) (r : Fin n) (hall : ∀ v, Reach w' r v) :
    n ≤ edgeCount n w := by
  classical
  have hmin : ∀ v, ∃ m, Within w' r m v ∧ ∀ j < m, ¬ Within w' r j v := fun v => by
    obtain ⟨k, hk⟩ := reach_within w' r v (hall v)
    exact within_min w' r v k hk
  obtain ⟨hop, hhop⟩ : ∃ hop : Fin n → Nat, ∀ v, Within w' r (hop v) v ∧ ∀ j < hop v, ¬ Within w' r j v :=
    ⟨fun v => Classical.choose (hmin v), fun v => Classical.choose_spec (hmin v)⟩
  have hle : ∀ v k, Within w' r k v → hop v ≤ k := fun v k hk =>
    Nat.le_of_not_lt (fun hlt => (hhop v).2 k hlt hk)
  have hpar : ∀ v, v ≠ r → ∃ c, 0 < w' c v ∧ hop c < hop v := by
    intro v hv
    have h1 := (hhop v).1
    cases hm : hop v with
    | zero => rw [hm] at h1; exact absurd h1 hv
    | succ m =>
      rw [hm] at h1
      rcases h1 with h1 | ⟨c, hc, hcv⟩
      · exact absurd h1 ((hhop v).2 m (by omega))
      · exact ⟨c, hcv, by have := hle c m hc; omega⟩
  obtain ⟨par, hparspec⟩ : ∃ par : Fin n → Fin n, ∀ v, v ≠ r → 0 < w' (par v) v ∧ hop (par v) < hop v :=
    ⟨fun v => if h : v = r then r else Classical.choose (hpar v h), fun v hv => by
      simp only [hv, ↓reduceDIte]; exact Classical.choose_spec (hpar v hv)⟩
  let e : Fin n → Fin n × Fin n := fun v => norm2 v (par v)
  let L := ((List.finRange n).erase r).map e
  have hmemL : ∀ v, v ∈ (List.finRange n).erase r ↔ v ≠ r := fun v => by
    rw [(List.nodup_finRange n).mem_erase_iff]; simp [List.mem_finRange]
  have hLnodup : L.Nodup := by
    apply nodup_map_of_inj e _ ((List.nodup_finRange n).erase r)
    intro a ha b hb hab
    rcases norm2_eq hab with h | h
    · exact h.1
    · have h1 := (hparspec a ((hmemL a).mp ha)).2
      have h2 := (hparspec b ((hmemL b).mp hb)).2
      rw [h.2] at h1; rw [← h.1] at h2
      omega
  have htop : norm2 p q ∉ L := by
    intro hmem
    obtain ⟨v, hv, hev⟩ := List.mem_map.mp hmem
    have hpos := (hparspec v ((hmemL v).mp hv)).1
    rcases norm2_eq hev with h | h
    · rw [← h.1, ← h.2] at hcut2; rw [hcut2] at hpos; exact Rat.lt_irrefl hpos
    · rw [← h.1, ← h.2] at hcut1; rw [hcut1] at hpos; exact Rat.lt_irrefl hpos
  have hM : (norm2 p q :: L).Nodup := List.nodup_cons.mpr ⟨htop, hLnodup⟩
  have hsubset : (norm2 p q :: L) ⊆ pairs w := by
    intro t ht
    rcases List.mem_cons.mp ht with ht | ht
    · subst ht; exact norm2_mem w hsym hloop p q hpq
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      have hpos := hsub _ _ (hparspec v ((hmemL v).mp hv)).1
      exact norm2_mem w hsym hloop v (par v) (by rw [hsym]; exact hpos)
  have hlen := List.Nodup.length_le_of_subset hM hsubset
  rw [pairs_length] at hlen
  have hr : r ∈ List.finRange n := List.mem_finRange r
  have : (norm2 p q :: L).length = n := by
    simp only [List.length_cons, L, List.length_map, List.length_erase_of_mem hr, List.length_finRange]
    have := r.isLt; omega
  omega

/-- The graph with the edge p–q taken away. -/
def without (w : Fin n → Fin n → Rat) (p q : Fin n) : Fin n → Fin n → Rat :=
  fun c b => if (c = p ∧ b = q) ∨ (c = q ∧ b = p) then 0 else w c b

/-- In a tree every edge is a bridge: a side for each end, and no other edge crosses between them. -/
theorem bridge (w : Fin n → Fin n → Rat) (ht : IsTree n w) (p q : Fin n) (hpq : 0 < w p q) :
    ∃ S : Fin n → Bool, S q = true ∧ S p = false ∧
      ∀ c b, 0 < w c b → ¬((c = p ∧ b = q) ∨ (c = q ∧ b = p)) → S c = S b := by
  classical
  obtain ⟨⟨hsym, hloop, hnn⟩, hconn, hcount⟩ := ht
  let w' := without w p q
  have hstep : ∀ c b, 0 < w c b → ¬((c = p ∧ b = q) ∨ (c = q ∧ b = p)) → 0 < w' c b := by
    intro c b h hn; simp only [w', without, hn, ↓reduceIte]; exact h
  refine ⟨fun v => decide (Reach w' q v), by simp [Reach.refl], ?_, ?_⟩
  · simp only [decide_eq_false_iff_not]
    intro hp
    have hall : ∀ v, Reach w' q v := by
      intro v
      have hr : Reach w q v := D_reach w n q v (hconn q v)
      induction hr with
      | refl => exact Reach.refl
      | @step c b _ hcb ih =>
        by_cases he : (c = p ∧ b = q) ∨ (c = q ∧ b = p)
        · rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Reach.refl
          · exact hp
        · exact Reach.step ih (hstep c b hcb he)
    have := count_ge w w' hsym hloop
      (fun a b h => by
        simp only [w', without] at h
        split at h
        · exact absurd h (Rat.lt_irrefl)
        · exact h)
      p q hpq (by simp [w', without]) (by simp [w', without]) q hall
    omega
  · intro c b hcb hn
    have hn' : ¬((b = p ∧ c = q) ∨ (b = q ∧ c = p)) := by grind
    have hbc : 0 < w b c := by rw [hsym]; exact hcb
    simp only [decide_eq_decide]
    exact ⟨fun h => Reach.step h (hstep c b hcb hn), fun h => Reach.step h (hstep b c hbc hn')⟩

end Tree

/-! ## C. Sums, and what the bridges say about distances -/

theorem one_div_pos {a : Rat} (h : 0 < a) : 0 < 1 / a := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr h

section Sums
variable {α : Type}

theorem lsum_add (l : List α) (f g : α → Rat) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem lsum_sub (l : List α) (f g : α → Rat) :
    (l.map (fun i => f i - g i)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem lsum_mul (l : List α) (c : Rat) (f : α → Rat) :
    (l.map (fun i => c * f i)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem lsum_le (l : List α) (f g : α → Rat) (h : ∀ i, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a; grind

theorem lsum_nonneg (l : List α) (f : α → Rat) (h : ∀ i, 0 ≤ f i) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a; grind

theorem lsum_zero_of (l : List α) (f : α → Rat) (h : ∀ v ∈ l, f v = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    grind

theorem lsum_ge_single (l : List α) (f : α → Rat) (h : ∀ i, 0 ≤ f i) (j : α) (hj : j ∈ l) :
    f j ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hj with hj | hj
    · subst hj; have := lsum_nonneg l f h; grind
    · have := ih hj; have := h a; grind

theorem lsum_comm {β : Type} (l : List α) (m : List β) (g : α → β → Rat) :
    (l.map (fun a => (m.map (g a)).sum)).sum = (m.map (fun b => (l.map (fun a => g a b)).sum)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (lsum_zero_of m (fun _ => (0 : Rat)) (fun _ _ => rfl)).symm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← lsum_add]

theorem lsum_single [DecidableEq α] (l : List α) (hl : l.Nodup) (y : α) (hy : y ∈ l) (c : Rat) :
    (l.map (fun v => if v = y then c else 0)).sum = c := by
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a = y
    · subst ha
      rw [lsum_zero_of l _ (fun v hv => by
        have : v ≠ a := fun e => hl.1 (e ▸ hv)
        simp [this])]
      simp only [↓reduceIte]; grind
    · simp only [ha, ↓reduceIte]
      rw [ih hl.2 (by rcases List.mem_cons.mp hy with h | h; exact absurd h.symm ha; exact h)]
      grind

theorem lsum_count (l : List α) (p : α → Bool) :
    ((l.filter p).length : Rat) = (l.map (fun v => if p v then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p a <;> simp [ih] <;> grind

end Sums

section Dist
variable {n : Nat} (w : Fin n → Fin n → Rat)

theorem AtMost_mono {L L' : Rat} {o : Option Rat} (h : AtMost L o) (hl : L ≤ L') : AtMost L' o := by
  obtain ⟨v, hv, hvL⟩ := h; exact ⟨v, hv, by grind⟩

theorem dist_self (a : Fin n) : AtMost 0 (dist n w a a) := by
  rw [dist_eq]; exact D_mono_le w 0 n (Nat.zero_le _) a a 0 (D_self w a)

theorem dist_edge (a b : Fin n) (h : 0 < w a b) : AtMost (1 / w a b) (dist n w a b) := by
  rw [dist_eq]
  have h1 := D_step w 0 a a b 0 (D_self w a) h
  have hn : 1 ≤ n := by have := a.isLt; omega
  exact AtMost_mono (D_mono_le w 1 n hn a b _ h1) (by grind)

theorem dist_three (a x y b : Fin n) (h1 : 0 < w a x) (h2 : 0 < w x y) (h3 : 0 < w y b) (hn : 3 ≤ n) :
    AtMost (1 / w a x + 1 / w x y + 1 / w y b) (dist n w a b) := by
  rw [dist_eq]
  have s1 := D_step w 0 a a x 0 (D_self w a) h1
  have s2 := D_step w 1 a x y _ s1 h2
  have s3 := D_step w 2 a y b _ s2 h3
  exact AtMost_mono (D_mono_le w 3 n hn a b _ s3) (by grind)

theorem ne_of_edge (hloop : ∀ a, w a a = 0) {a b : Fin n} (h : 0 < w a b) : a ≠ b := by
  intro e; subst e; rw [hloop] at h; exact Rat.lt_irrefl h

/-- A bridge's side, as a potential: it climbs 1/w only across the bridge. -/
theorem cut_step (hsym : ∀ a b, w a b = w b a) (p q : Fin n) (hpq : 0 < w p q) (S : Fin n → Bool)
    (hS : ∀ c b, 0 < w c b → ¬((c = p ∧ b = q) ∨ (c = q ∧ b = p)) → S c = S b) (c b : Fin n) (hcb : 0 < w c b) :
    (if S b then 1 / w p q else 0) - (if S c then 1 / w p q else 0) ≤
      (if (c = p ∧ b = q) ∨ (c = q ∧ b = p) then 1 / w c b else 0) := by
  have hpos := one_div_pos hpq
  by_cases he : (c = p ∧ b = q) ∨ (c = q ∧ b = p)
  · have hw : w c b = w p q := by
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hsym _ _
    simp only [he, ↓reduceIte, hw]
    split <;> split <;> grind
  · simp only [he, ↓reduceIte, hS c b hcb he]
    split <;> grind

/-- Across a tree's edge p–q, nothing is shorter than the edge. -/
theorem dist_cut (ht : IsTree n w) (p q : Fin n) (hpq : 0 < w p q) :
    Each (fun v => 1 / w p q ≤ v) (dist n w p q) := by
  obtain ⟨S, hq, hp, hS⟩ := bridge w ht p q hpq
  have hsym := ht.1.1
  let g : Fin n → Rat := fun v => if S v then 1 / w p q else 0
  have hg : ∀ c b, 0 < w c b → g b - g c ≤ 1 / w c b := by
    intro c b hcb
    have h1 := cut_step w hsym p q hpq S hS c b hcb
    have h2 := one_div_pos hcb
    simp only [g]; split at h1 <;> grind
  intro v hv
  have := D_ge w g hg n p q v (by rw [← dist_eq]; exact hv)
  simp [g, hq, hp] at this
  grind

/-- From z beside x to u beside y, every walk crosses z–x, x–y and y–u. -/
theorem dist_cut3 (ht : IsTree n w) (x y z u : Fin n) (hxy : 0 < w x y) (hzx : 0 < w z x) (hyu : 0 < w y u)
    (hzy : z ≠ y) (hux : u ≠ x) :
    Each (fun v => 1 / w z x + 1 / w x y + 1 / w y u ≤ v) (dist n w z u) := by
  have hsym := ht.1.1
  have hloop := ht.1.2.1
  have hxy' := ne_of_edge w hloop hxy
  have hzx' := ne_of_edge w hloop hzx
  have hyu' := ne_of_edge w hloop hyu
  obtain ⟨S1, h1q, h1p, hS1⟩ := bridge w ht z x hzx
  obtain ⟨S2, h2q, h2p, hS2⟩ := bridge w ht x y hxy
  obtain ⟨S3, h3q, h3p, hS3⟩ := bridge w ht y u hyu
  let g : Fin n → Rat := fun v =>
    (if S1 v then 1 / w z x else 0) + (if S2 v then 1 / w x y else 0) + (if S3 v then 1 / w y u else 0)
  have hg : ∀ c b, 0 < w c b → g b - g c ≤ 1 / w c b := by
    intro c b hcb
    have c1 := cut_step w hsym z x hzx S1 hS1 c b hcb
    have c2 := cut_step w hsym x y hxy S2 hS2 c b hcb
    have c3 := cut_step w hsym y u hyu S3 hS3 c b hcb
    have pos := one_div_pos hcb
    simp only [g]
    split at c1 <;> split at c2 <;> split at c3 <;> grind
  have e1y : S1 y = true := by rw [← hS1 x y hxy (by grind)]; exact h1q
  have e1u : S1 u = true := by rw [← hS1 y u hyu (by grind)]; exact e1y
  have e2z : S2 z = false := by rw [hS2 z x hzx (by grind)]; exact h2p
  have e2u : S2 u = true := by rw [← hS2 y u hyu (by grind)]; exact h2q
  have e3x : S3 x = false := by rw [hS3 x y hxy (by grind)]; exact h3p
  have e3z : S3 z = false := by rw [hS3 z x hzx (by grind)]; exact e3x
  intro v hv
  have := D_ge w g hg n z u v (by rw [← dist_eq]; exact hv)
  simp [g, h1p, e1u, e2z, e2u, e3z, h3q] at this
  grind

end Dist

section Main
variable {n : Nat} (w : Fin n → Fin n → Rat)

theorem sf_add (f g : Fin n → Rat) : sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := lsum_add _ f g
theorem sf_sub (f g : Fin n → Rat) : sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := lsum_sub _ f g
theorem sf_mul (c : Rat) (f : Fin n → Rat) : sumFin n (fun i => c * f i) = c * sumFin n f := lsum_mul _ c f
theorem sf_le (f g : Fin n → Rat) (h : ∀ i, f i ≤ g i) : sumFin n f ≤ sumFin n g := lsum_le _ f g h
theorem sf_nonneg (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin n f := lsum_nonneg _ f h
theorem sf_ge (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) (j : Fin n) : f j ≤ sumFin n f :=
  lsum_ge_single _ f h j (List.mem_finRange j)
theorem sf_single (y : Fin n) (c : Rat) : sumFin n (fun v => if v = y then c else 0) = c :=
  lsum_single _ (List.nodup_finRange n) y (List.mem_finRange y) c
theorem sf_comm (g : Fin n → Fin n → Rat) :
    sumFin n (fun a => sumFin n (fun b => g a b)) = sumFin n (fun b => sumFin n (fun a => g a b)) :=
  lsum_comm _ _ g
theorem sf_congr (f g : Fin n → Rat) (h : ∀ i, f i = g i) : sumFin n f = sumFin n g := by
  rw [show f = g from funext h]

theorem degree_eq (x : Fin n) : (degree n w x : Rat) = sumFin n (fun v => if 0 < w x v then 1 else 0) := by
  unfold degree sumFin
  rw [lsum_count]
  simp only [decide_eq_true_eq]

/-- The neighbours of x other than y: one fewer than x's degree. -/
theorem count_others (x y : Fin n) (hxy : 0 < w x y) :
    sumFin n (fun v => if 0 < w x v ∧ v ≠ y then 1 else 0) = (degree n w x : Rat) - 1 := by
  have h1 := sf_single y (1 : Rat)
  rw [degree_eq]
  have h2 : sumFin n (fun v => if 0 < w x v then (1 : Rat) else 0) =
      sumFin n (fun v => if 0 < w x v ∧ v ≠ y then 1 else 0) + sumFin n (fun v => if v = y then (1 : Rat) else 0) := by
    rw [← sf_add]; apply sf_congr; intro v
    by_cases hv : v = y
    · subst hv; simp [hxy] <;> grind
    · simp [hv] <;> split <;> grind
  grind

theorem total_pos (hw : Weighted n w) (x y : Fin n) (hxy : 0 < w x y) : 0 < total n w x := by
  have := sf_ge (w x) (fun i => hw.2.2 x i) y
  unfold total; grind

theorem walk_sum (x : Fin n) (hW : 0 < total n w x) : sumFin n (walk n w x) = 1 := by
  have : sumFin n (walk n w x) = (total n w x)⁻¹ * sumFin n (w x) := by
    rw [← sf_mul]; apply sf_congr; intro v; unfold walk; rw [Rat.div_def, Rat.mul_comm]
  rw [this]; unfold total at hW ⊢
  exact Rat.inv_mul_cancel _ (by grind)

theorem walk_nonneg (hw : Weighted n w) (x v : Fin n) (hW : 0 < total n w x) : 0 ≤ walk n w x v := by
  unfold walk; rw [Rat.div_def]
  exact Rat.mul_nonneg (hw.2.2 x v) (Rat.le_of_lt (Rat.inv_pos.mpr hW))

theorem no_triangle (ht : IsTree n w) (x y v : Fin n) (hxy : 0 < w x y) (hx : 0 < w x v) (hy : 0 < w y v) :
    False := by
  have hsym := ht.1.1
  have hloop := ht.1.2.1
  have hvy : v ≠ y := fun e => by subst e; rw [hloop] at hy; exact Rat.lt_irrefl hy
  have hvx : v ≠ x := fun e => by subst e; rw [hloop] at hx; exact Rat.lt_irrefl hx
  have h3 := dist_cut3 w ht x y v v hxy (by rw [hsym]; exact hx) hy hvy hvx
  obtain ⟨t, ht0, htle⟩ := dist_self w v
  have := h3 t ht0
  have := one_div_pos hxy; have := one_div_pos hy; have := one_div_pos (show 0 < w v x by rw [hsym]; exact hx)
  grind

/-- The potential on the two walks' supports: falling 1/w into x, the edge's own 1/w across it (signed by which way
mass flows), rising 1/w out of y. -/
def pot (x y : Fin n) (ε : Rat) (v : Fin n) : Rat :=
  if v = x then 0 else if v = y then ε / w x y
  else if 0 < w x v then -(1 / w x v) else if 0 < w y v then ε / w x y + 1 / w y v else 0

theorem pot_pair (ht : IsTree n w) (x y : Fin n) (hxy : 0 < w x y) (ε : Rat) (hε1 : -1 ≤ ε) (hε2 : ε ≤ 1)
    (a b : Fin n) (ha : 0 < w x a) (hb : 0 < w y b) (d : Rat) (hd : dist n w a b = some d) :
    pot w x y ε b - pot w x y ε a ≤ d := by
  have hsym := ht.1.1
  have hloop := ht.1.2.1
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
      have := dist_cut w ht a b (by rw [hsym]; exact hxy) d hd
      rw [hsym] at this
      simp only [pot, ↓reduceIte, hxy'.symm]
      grind
    · have hnx : ¬ 0 < w x b := fun h => no_triangle w ht x a b hxy h hb
      have := dist_cut w ht a b hb d hd
      simp only [pot, ↓reduceIte, hbx, hby, hnx, hb, hxy'.symm]
      grind
  · by_cases hbx : b = x
    · subst hbx
      have := dist_cut w ht a b (by rw [hsym]; exact ha) d hd
      rw [hsym] at this
      simp only [pot, ↓reduceIte, hax, hay, ha]
      grind
    · have hnx : ¬ 0 < w x b := fun h => no_triangle w ht x y b hxy h hb
      have := dist_cut3 w ht x y a b hxy (by rw [hsym]; exact ha) hb hay hbx d hd
      rw [hsym a x] at this
      simp only [pot, ↓reduceIte, hax, hay, ha, hbx, hby, hnx, hb]
      grind

theorem walk_pot_x (hw : Weighted n w) (x y : Fin n) (hxy : 0 < w x y) (ε : Rat) (v : Fin n) :
    walk n w x v * pot w x y ε v =
      ε / total n w x * (if v = y then 1 else 0) - 1 / total n w x * (if 0 < w x v ∧ v ≠ y then 1 else 0) := by
  have hloop := hw.2.1
  have hxy' := ne_of_edge w hloop hxy
  have hW := total_pos w hw x y hxy
  unfold walk
  by_cases hvx : v = x
  · subst hvx; simp [pot, hloop, hxy'] <;> grind
  · by_cases hvy : v = y
    · subst hvy; simp only [pot, hvx, ↓reduceIte, hxy]; grind
    · by_cases hv : 0 < w x v
      · simp only [pot, hvx, hvy, hv, ↓reduceIte]; grind
      · have : w x v = 0 := by have := hw.2.2 x v; grind
        simp only [pot, hvx, hvy, ↓reduceIte, this]; grind

theorem walk_pot_y (ht : IsTree n w) (x y : Fin n) (hxy : 0 < w x y) (ε : Rat) (v : Fin n) :
    walk n w y v * pot w x y ε v =
      ε / (total n w y * w x y) * (w y v - w x y * (if v = x then 1 else 0)) +
        1 / total n w y * (if 0 < w y v ∧ v ≠ x then 1 else 0) := by
  have hw := ht.1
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
      · have hnx : ¬ 0 < w x v := fun h => no_triangle w ht x y v hxy h hv
        simp only [pot, hvx, hvy, hv, hnx, ↓reduceIte]; grind
      · have : w y v = 0 := by have := hw.2.2 y v; grind
        simp only [pot, hvx, hvy, ↓reduceIte, this]; grind

theorem sign_exists (s : Rat) : ∃ ε : Rat, -1 ≤ ε ∧ ε ≤ 1 ∧ ε * s = max s (-s) := by
  by_cases hs : 0 ≤ s
  · exact ⟨1, by grind, by grind, by rw [Rat.max_def]; split <;> grind⟩
  · exact ⟨-1, by grind, by grind, by rw [Rat.max_def]; split <;> grind⟩

theorem closed_identity (ε Wx Wy w dx dy : Rat) (_hWx : 0 < Wx) (_hWy : 0 < Wy) (_hw : 0 < w) :
    (dx - 1) / Wx + (dy - 1) / Wy + ε * (1 - w / Wx - w / Wy) / w =
      ε / (Wy * w) * (Wy - w) + 1 / Wy * (dy - 1) - (ε / Wx - 1 / Wx * (dx - 1)) := by
  grind

/-- Weak duality: every plan costs at least the closed form. -/
theorem lower (ht : IsTree n w) (x y : Fin n) (hxy : 0 < w x y) (π : Fin n → Fin n → Rat)
    (hπ : IsPlan n w x y π) : closedW1 n w x y ≤ cost n w π := by
  have hw := ht.1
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
  have hterm : ∀ a b, π a b * (pot w x y ε b - pot w x y ε a) ≤ π a b * (dist n w a b).getD 0 := by
    intro a b
    by_cases ha : 0 < w x a
    · by_cases hb : 0 < w y b
      · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (ht.2.1 a b)
        have := pot_pair w ht x y hxy ε hε1 hε2 a b ha hb d hd
        rw [hd]
        exact Rat.mul_le_mul_of_nonneg_left this (hπ0 a b)
      · rw [hcol0 a b hb]; grind
    · rw [hrow0 a b ha]; grind
  have hcost : sumFin n (fun a => sumFin n (fun b => π a b * (pot w x y ε b - pot w x y ε a))) ≤ cost n w π := by
    unfold cost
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
    rw [sf_congr _ _ (walk_pot_y w ht x y hxy ε), sf_add, sf_mul, sf_mul, sf_sub, sf_mul, sf_single,
      count_others w y x hyx]
    unfold total; grind
  rw [hsplit, hEx, hEy] at hcost
  unfold closedW1
  simp only
  rw [← hεs, closed_identity ε (total n w x) (total n w y) (w x y) _ _ hWx hWy hxy]
  exact hcost

/-! ## D. A plan that meets it -/

/-- 1 at x's neighbours other than y. -/
def chi (x y a : Fin n) : Rat := if 0 < w x a ∧ a ≠ y then 1 else 0
def dlt (x b : Fin n) : Rat := if b = x then 1 else 0
/-- The walk from x off y: what it puts on x's other neighbours. -/
def phi (x y a : Fin n) : Rat := chi w x y a * (w x a / total n w x)

theorem chi_nonneg (x y a : Fin n) : 0 ≤ chi w x y a := by unfold chi; split <;> grind
theorem dlt_nonneg (x b : Fin n) : 0 ≤ dlt x b := by unfold dlt; split <;> grind
theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))
theorem phi_nonneg (hw : Weighted n w) (x y a : Fin n) (hW : 0 < total n w x) : 0 ≤ phi w x y a :=
  Rat.mul_nonneg (chi_nonneg w x y a) (div_nonneg' (hw.2.2 x a) hW)
theorem chi_sum (x y : Fin n) (hxy : 0 < w x y) : sumFin n (chi w x y) = (degree n w x : Rat) - 1 := by
  unfold chi; exact count_others w x y hxy
theorem dlt_sum (x : Fin n) : sumFin n (dlt x) = 1 := by unfold dlt; exact sf_single x 1

theorem walk_split (hw : Weighted n w) (x y : Fin n) (a : Fin n) :
    walk n w x a = phi w x y a + w x y / total n w x * dlt y a := by
  unfold walk phi chi dlt
  by_cases hay : a = y
  · subst hay; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]; grind
  · simp only [ne_eq, hay, not_false_eq_true, and_true, ↓reduceIte]
    by_cases ha : 0 < w x a
    · simp only [ha, ↓reduceIte]; grind
    · have : w x a = 0 := by have := hw.2.2 x a; grind
      simp only [this]; grind

theorem phi_sum (hw : Weighted n w) (x y : Fin n) (hxy : 0 < w x y) :
    sumFin n (phi w x y) = 1 - w x y / total n w x := by
  have h := walk_sum w x (total_pos w hw x y hxy)
  rw [sf_congr _ _ (walk_split w hw x y), sf_add, sf_mul, dlt_sum] at h
  grind

theorem bnd_gen (x y a u v : Fin n) (hW : 0 < total n w x)
    (hd : 0 < w x a → AtMost (1 / w x a) (dist n w u v)) :
    phi w x y a * (dist n w u v).getD 0 ≤ 1 / total n w x * chi w x y a := by
  unfold phi chi
  by_cases h : 0 < w x a ∧ a ≠ y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    obtain ⟨d, hd1, hd2⟩ := hd h.1
    rw [hd1]; simp only [Option.getD_some]
    have hpos : 0 ≤ 1 * (w x a / total n w x) := by
      have := div_nonneg' (Rat.le_of_lt h.1) hW; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hd2 hpos
    have e : 1 * (w x a / total n w x) * (1 / w x a) = 1 / total n w x * 1 := by have := h.1; grind
    rw [e] at h2
    grind
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; grind

theorem alg_mid (p q Wx Wy wv d : Rat) (hp : 0 < p) (hq : 0 < q) (hWx : 0 < Wx) (hWy : 0 < Wy) (_hwv : 0 < wv)
    (h : 1 * (p / Wx) * (1 * (q / Wy)) * d ≤ 1 * (p / Wx) * (1 * (q / Wy)) * (1 / p + 1 / wv + 1 / q)) :
    1 * (p / Wx) * (1 * (q / Wy)) * d ≤
      1 * (1 * (q / Wy)) / Wx + 1 * (p / Wx) * (1 * (q / Wy)) / wv + 1 * (p / Wx) * 1 / Wy := by
  have e : 1 * (p / Wx) * (1 * (q / Wy)) * (1 / p + 1 / wv + 1 / q) =
      1 * (1 * (q / Wy)) / Wx + 1 * (p / Wx) * (1 * (q / Wy)) / wv + 1 * (p / Wx) * 1 / Wy := by grind
  rw [e] at h; exact h

theorem alg_cols (α β d ψ : Rat) (h1 : 0 < 1 - α) (h2 : 0 < 1 - β) :
    d * (β / (1 - α) * (1 - α)) + ψ * ((1 - α - β) / ((1 - α) * (1 - β)) * (1 - α) + α / (1 - β) * 1) =
      ψ + β * d := by
  grind

theorem alg_cost_pos (α β Wx Wy wv dx dy : Rat) (h1 : 0 < 1 - α) (h2 : 0 < 1 - β) (hWx : 0 < Wx) (hWy : 0 < Wy)
    (_hwv : 0 < wv) :
    β / (1 - α) / Wx * ((dx - 1) * 1) + (1 - α - β) / ((1 - α) * (1 - β)) / Wx * ((dx - 1) * (1 - β)) +
        (1 - α - β) / ((1 - α) * (1 - β)) / wv * ((1 - α) * (1 - β)) +
        (1 - α - β) / ((1 - α) * (1 - β)) / Wy * ((1 - α) * (dy - 1)) +
        α / (1 - β) / Wy * (1 * (dy - 1)) =
      (dx - 1) / Wx + (dy - 1) / Wy + (1 - α - β) / wv := by
  grind

theorem bnd_mid (ht : IsTree n w) (x y : Fin n) (hxy : 0 < w x y) (a b : Fin n) :
    phi w x y a * phi w y x b * (dist n w a b).getD 0 ≤
      chi w x y a * phi w y x b / total n w x + phi w x y a * phi w y x b / w x y +
        phi w x y a * chi w y x b / total n w y := by
  have hw := ht.1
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
      obtain ⟨d, hd1, hd2⟩ := dist_three w a x y b (by rw [hsym]; exact ha.1) hxy hb.1 hn
      rw [hd1]; simp only [Option.getD_some]
      rw [hsym a x] at hd2
      have hp : 0 ≤ 1 * (w x a / total n w x) * (1 * (w y b / total n w y)) := by
        have := div_nonneg' (Rat.le_of_lt ha.1) hWx
        have := div_nonneg' (Rat.le_of_lt hb.1) hWy
        have := Rat.mul_nonneg this (by assumption : 0 ≤ w x a / total n w x); grind
      exact alg_mid (w x a) (w y b) _ _ (w x y) d ha.1 hb.1 hWx hWy hxy (Rat.mul_le_mul_of_nonneg_left hd2 hp)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]; grind
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]; grind

theorem sf2_add (F G : Fin n → Fin n → Rat) :
    sumFin n (fun a => sumFin n (fun b => F a b + G a b)) =
      sumFin n (fun a => sumFin n (fun b => F a b)) + sumFin n (fun a => sumFin n (fun b => G a b)) := by
  rw [← sf_add]; apply sf_congr; intro a; exact sf_add _ _

theorem sf2_prod (c : Rat) (f g : Fin n → Rat) :
    sumFin n (fun a => sumFin n (fun b => c * (f a * g b))) = c * (sumFin n f * sumFin n g) := by
  have h : ∀ a, sumFin n (fun b => c * (f a * g b)) = (c * sumFin n g) * f a := by
    intro a
    rw [sf_congr _ (fun b => (c * f a) * g b) (fun b => by grind), sf_mul]; grind
  rw [sf_congr _ _ h, sf_mul]; grind

theorem plan_rows (A B ψ : Fin n → Rat) (x a : Fin n) :
    sumFin n (fun b => A a * dlt x b + B a * ψ b) = A a + B a * sumFin n ψ := by
  rw [sf_add, sf_mul, sf_mul, dlt_sum]; grind

theorem plan_cols (A B ψ : Fin n → Rat) (x b : Fin n) :
    sumFin n (fun a => A a * dlt x b + B a * ψ b) = dlt x b * sumFin n A + ψ b * sumFin n B := by
  rw [sf_congr _ (fun a => dlt x b * A a + ψ b * B a) (fun a => by grind), sf_add, sf_mul, sf_mul]

theorem p_in (ht : IsTree n w) (x y : Fin n) (hxy : 0 < w x y) (a b : Fin n) :
    phi w x y a * dlt x b * (dist n w a b).getD 0 ≤ 1 / total n w x * (chi w x y a * dlt x b) := by
  have hsym := ht.1.1
  unfold dlt
  by_cases hb : b = x
  · subst hb; simp only [↓reduceIte]
    have := bnd_gen w b y a a b (total_pos w ht.1 b y hxy) (fun h => by
      have := dist_edge w a b (by rw [hsym]; exact h); rw [hsym a b] at this; exact this)
    grind
  · simp only [hb, ↓reduceIte]; grind

theorem p_out (ht : IsTree n w) (x y : Fin n) (hxy : 0 < w x y) (a b : Fin n) :
    dlt y a * phi w y x b * (dist n w a b).getD 0 ≤ 1 / total n w y * (dlt y a * chi w y x b) := by
  have hsym := ht.1.1
  unfold dlt
  by_cases ha : a = y
  · subst ha; simp only [↓reduceIte]
    have := bnd_gen w a x b a b (total_pos w ht.1 a x (by rw [hsym]; exact hxy)) (fun h => dist_edge w a b h)
    grind
  · simp only [ha, ↓reduceIte]; grind

theorem p_edge (ht : IsTree n w) (x y : Fin n) (hxy : 0 < w x y) (a b : Fin n) :
    dlt y a * dlt x b * (dist n w a b).getD 0 ≤ 1 / w x y * (dlt y a * dlt x b) := by
  have hsym := ht.1.1
  unfold dlt
  by_cases ha : a = y
  · by_cases hb : b = x
    · subst ha; subst hb; simp only [↓reduceIte]
      obtain ⟨d, hd1, hd2⟩ := dist_edge w a b (by rw [hsym]; exact hxy)
      rw [hd1]; simp only [Option.getD_some]; rw [hsym] at hd2; grind
    · simp only [hb, ↓reduceIte]; grind
  · simp only [ha, ↓reduceIte]; grind

/-- When the edge's own flow runs from x's side to y's (1 − w/W_x − w/W_y ≥ 0): x's other neighbours send x what y's
walk wants there and the rest on through, and y's share goes to y's other neighbours. -/
theorem plan_pos (ht : IsTree n w) (x y : Fin n) (hxy : 0 < w x y)
    (hs : 0 ≤ 1 - w x y / total n w x - w x y / total n w y) :
    ∃ π, IsPlan n w x y π ∧ cost n w π ≤ closedW1 n w x y := by
  have hw := ht.1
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
  · unfold cost
    let c1 := β / (1 - α) / total n w x
    let c2 := (1 - α - β) / ((1 - α) * (1 - β)) / total n w x
    let c3 := (1 - α - β) / ((1 - α) * (1 - β)) / w x y
    let c4 := (1 - α - β) / ((1 - α) * (1 - β)) / total n w y
    let c5 := α / (1 - β) / total n w y
    have hterm : ∀ a b, (A a * dlt x b + B a * phi w y x b) * (dist n w a b).getD 0 ≤
        c1 * (chi w x y a * dlt x b) + c2 * (chi w x y a * phi w y x b) + c3 * (phi w x y a * phi w y x b) +
          c4 * (phi w x y a * chi w y x b) + c5 * (dlt y a * chi w y x b) := by
      intro a b
      have q1 := Rat.mul_le_mul_of_nonneg_left (p_in w ht x y hxy a b) hcA
      have q2 := Rat.mul_le_mul_of_nonneg_left (bnd_mid w ht x y hxy a b) hk
      have q3 := Rat.mul_le_mul_of_nonneg_left (p_out w ht x y hxy a b) hcB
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
theorem plan_neg (ht : IsTree n w) (x y : Fin n) (hxy : 0 < w x y)
    (hs : 1 - w x y / total n w x - w x y / total n w y < 0) :
    ∃ π, IsPlan n w x y π ∧ cost n w π ≤ closedW1 n w x y := by
  have hw := ht.1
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
  · unfold cost
    have hterm : ∀ a b, (A a * dlt x b + B a * phi w y x b) * (dist n w a b).getD 0 ≤
        1 / total n w x * (chi w x y a * dlt x b) + (-(1 - α - β)) / w x y * (dlt y a * dlt x b) +
          1 / total n w y * (dlt y a * chi w y x b) := by
      intro a b
      have q1 := p_in w ht x y hxy a b
      have q2 := Rat.mul_le_mul_of_nonneg_left (p_edge w ht x y hxy a b) (show 0 ≤ -(1 - α - β) by grind)
      have q3 := p_out w ht x y hxy a b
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

end Main

/-- IRL-008: on every edge of every finite weighted tree, the cheapest plan costs exactly the closed form. -/
theorem solves : Target := by
  intro n w ht x y hxy
  refine ⟨fun π hπ => lower w ht x y hxy π hπ, ?_⟩
  obtain ⟨π, hπ, hle⟩ : ∃ π, IsPlan n w x y π ∧ cost n w π ≤ closedW1 n w x y := by
    by_cases hs : 0 ≤ 1 - w x y / total n w x - w x y / total n w y
    · exact plan_pos w ht x y hxy hs
    · exact plan_neg w ht x y hxy (by grind)
  exact ⟨π, hπ, Rat.le_antisymm hle (lower w ht x y hxy π hπ)⟩

end IRL.Targets.OP008

#print axioms IRL.Targets.OP008.solves
