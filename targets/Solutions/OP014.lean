/-
IRL-014 solved: trust is conserved (docs/open-problems.md#irl-014, docs/formal.md TB1). Each step, what S holds is
what its own accounts handed among themselves plus what crossed in; an account hands out at most what it has (all of
it, to friends in proportion to weight, or keeps it), so S holds at most what it held plus what crossed. By induction,
what S holds after any number of steps is at most what it started with plus everything that crossed, and so is the
average of the last two steps. An account of S at the line L or above holds at least L, so at most crossed / L do.
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP014

/-- A sum over a list of accounts. -/
def sumL {n : Nat} (l : List (Fin n)) (f : Fin n → Rat) : Rat := (l.map f).sum

theorem sumL_nil {n : Nat} (f : Fin n → Rat) : sumL [] f = 0 := rfl

theorem sumL_cons {n : Nat} (a : Fin n) (l : List (Fin n)) (f : Fin n → Rat) :
    sumL (a :: l) f = f a + sumL l f := by simp [sumL]

theorem total_eq {n : Nat} (f : Fin n → Rat) : total n f = sumL (List.finRange n) f := rfl

theorem sumL_add {n : Nat} (l : List (Fin n)) (f g : Fin n → Rat) :
    sumL l (fun x => f x + g x) = sumL l f + sumL l g := by
  induction l with
  | nil => show (0 : Rat) = 0 + 0; grind
  | cons a l ih => rw [sumL_cons, sumL_cons, sumL_cons, ih]; grind

theorem sumL_le {n : Nat} (l : List (Fin n)) (f g : Fin n → Rat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumL l f ≤ sumL l g := by
  induction l with
  | nil => simp [sumL_nil]
  | cons a l ih =>
    rw [sumL_cons, sumL_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    grind

theorem sumL_nonneg {n : Nat} (l : List (Fin n)) (f : Fin n → Rat) (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumL l f := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    rw [sumL_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    grind

theorem sumL_zero {n : Nat} (l : List (Fin n)) (f : Fin n → Rat) (h : ∀ x ∈ l, f x = 0) : sumL l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumL_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; grind

theorem sumL_mul_left {n : Nat} (l : List (Fin n)) (c : Rat) (f : Fin n → Rat) :
    sumL l (fun x => c * f x) = c * sumL l f := by
  induction l with
  | nil => simp [sumL_nil]
  | cons a l ih => rw [sumL_cons, sumL_cons, ih]; grind

theorem sumL_congr {n : Nat} (l : List (Fin n)) (f g : Fin n → Rat) (h : ∀ x, f x = g x) : sumL l f = sumL l g := by
  have : f = g := funext h
  rw [this]

/-- Sums swap. -/
theorem sumL_comm {n : Nat} (l m : List (Fin n)) (g : Fin n → Fin n → Rat) :
    sumL l (fun a => sumL m (fun b => g a b)) = sumL m (fun b => sumL l (fun a => g a b)) := by
  induction l with
  | nil => rw [sumL_nil]; exact (sumL_zero m _ (fun _ _ => rfl)).symm
  | cons a l ih =>
    rw [sumL_cons, ih, ← sumL_add]
    exact sumL_congr m _ _ (fun b => (sumL_cons a l (fun a => g a b)).symm)

/-- A sum, over a list without repeats, of what is c at one place and 0 elsewhere, at most c. -/
theorem sumL_single_le {n : Nat} (l : List (Fin n)) (hl : l.Nodup) (S : Fin n → Bool) (i : Fin n) (c : Rat)
    (hc : 0 ≤ c) : sumL l (fun j => if S j then (if i = j then c else 0) else 0) ≤ c := by
  induction l with
  | nil => rw [sumL_nil]; exact hc
  | cons a l ih =>
    rw [sumL_cons]
    have hnd := List.nodup_cons.mp hl
    by_cases e : i = a
    · subst e
      have : sumL l (fun j => if S j then (if i = j then c else 0) else 0) = 0 := by
        apply sumL_zero
        intro x hx
        have : i ≠ x := fun h => hnd.1 (h ▸ hx)
        simp [this]
      rw [this]
      by_cases hs : S i <;> simp [hs] <;> grind
    · have := ih hnd.2
      by_cases hs : S a <;> simp [hs, e] <;> grind

theorem weighed_nonneg {n : Nat} (w : Fin n → Fin n → Rat) (hw : ∀ i j, 0 ≤ w i j) (i : Fin n) :
    0 ≤ weighed n w i := sumL_nonneg _ _ (fun j _ => hw i j)

theorem flow_nonneg {n : Nat} (w : Fin n → Fin n → Rat) (hw : ∀ i j, 0 ≤ w i j) (t : Fin n → Rat) (i j : Fin n)
    (ht : 0 ≤ t i) : 0 ≤ flow n w t i j := by
  unfold flow
  split
  · split
    · exact ht
    · exact Rat.le_refl
  · rename_i hW
    have hpos : 0 < weighed n w i := by have := weighed_nonneg w hw i; grind
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg ht (hw i j)) (Rat.le_of_lt (Rat.inv_pos.mpr hpos))

theorem after_nonneg {n : Nat} (w : Fin n → Fin n → Rat) (hw : ∀ i j, 0 ≤ w i j) (t₀ : Fin n → Rat)
    (h₀ : ∀ j, 0 ≤ t₀ j) (k : Nat) (j : Fin n) : 0 ≤ after n w t₀ k j := by
  induction k generalizing j with
  | zero => exact h₀ j
  | succ k ih => exact sumL_nonneg _ _ (fun i _ => flow_nonneg w hw _ i j (ih i))

/-- An account hands S at most what it has. -/
theorem out_le {n : Nat} (w : Fin n → Fin n → Rat) (hw : ∀ i j, 0 ≤ w i j) (t : Fin n → Rat) (S : Fin n → Bool)
    (i : Fin n) (ht : 0 ≤ t i) : total n (fun j => if S j then flow n w t i j else 0) ≤ t i := by
  rw [total_eq]
  by_cases hW : weighed n w i = 0
  · have : ∀ j, (if S j then flow n w t i j else 0) = (if S j then (if i = j then t i else 0) else 0) := by
      intro j; simp [flow, hW]
    rw [sumL_congr _ _ _ this]
    exact sumL_single_le _ (List.nodup_finRange n) S i (t i) ht
  · have hle : ∀ j ∈ List.finRange n, (if S j then flow n w t i j else 0) ≤ (t i / weighed n w i) * w i j := by
      intro j _
      have hf : flow n w t i j = (t i / weighed n w i) * w i j := by simp only [flow, hW, if_false]; grind
      have h0 := flow_nonneg w hw t i j ht
      by_cases hs : S j <;> simp [hs] <;> grind
    have := sumL_le _ _ _ hle
    rw [sumL_mul_left] at this
    have hw' : sumL (List.finRange n) (w i) = weighed n w i := rfl
    rw [hw'] at this
    have : t i / weighed n w i * weighed n w i = t i := by grind
    grind

/-- One step: S holds at most what it held, plus what crossed in. -/
theorem held_step {n : Nat} (w : Fin n → Fin n → Rat) (hw : ∀ i j, 0 ≤ w i j) (t : Fin n → Rat)
    (ht : ∀ j, 0 ≤ t j) (S : Fin n → Bool) :
    held n S (step n w t) ≤
      held n S t + total n (fun i => if S i then 0 else total n (fun j => if S j then flow n w t i j else 0)) := by
  let X : Fin n → Rat := fun i => total n (fun j => if S j then flow n w t i j else 0)
  have h1 : held n S (step n w t) = total n (fun i => X i) := by
    unfold held step
    rw [total_eq, total_eq]
    have : ∀ j, (if S j then total n (fun i => flow n w t i j) else 0) =
        sumL (List.finRange n) (fun i => if S j then flow n w t i j else 0) := by
      intro j
      by_cases hs : S j
      · simp [hs, total_eq]
      · simp only [hs]; exact (sumL_zero _ _ (fun _ _ => by simp)).symm
    rw [sumL_congr _ _ _ this, sumL_comm]
    rfl
  have h2 : total n (fun i => X i) =
      total n (fun i => if S i then X i else 0) + total n (fun i => if S i then 0 else X i) := by
    rw [total_eq, total_eq, total_eq, ← sumL_add]
    exact sumL_congr _ _ _ (fun i => by by_cases hs : S i <;> simp [hs] <;> grind)
  have h3 : total n (fun i => if S i then X i else 0) ≤ held n S t := by
    unfold held
    rw [total_eq, total_eq]
    exact sumL_le _ _ _ (fun i _ => by
      by_cases hs : S i
      · simp only [hs, if_true]; exact out_le w hw t S i (ht i)
      · simp [hs])
  rw [h1, h2]
  have : total n (fun i => if S i then 0 else X i) =
      total n (fun i => if S i then 0 else total n (fun j => if S j then flow n w t i j else 0)) := rfl
  grind

theorem crossedAt_nonneg {n : Nat} (w : Fin n → Fin n → Rat) (hw : ∀ i j, 0 ≤ w i j) (t₀ : Fin n → Rat)
    (h₀ : ∀ j, 0 ≤ t₀ j) (S : Fin n → Bool) (k : Nat) : 0 ≤ crossedAt n w t₀ S k := by
  apply sumL_nonneg
  intro i _
  by_cases hs : S i
  · simp [hs]
  · simp only [hs]
    apply sumL_nonneg
    intro j _
    by_cases hj : S j
    · simp only [hj, if_true]; exact flow_nonneg w hw _ i j (after_nonneg w hw t₀ h₀ k i)
    · simp [hj]

/-- The crossings over k steps, added up. -/
def upTo {n : Nat} (w : Fin n → Fin n → Rat) (t₀ : Fin n → Rat) (S : Fin n → Bool) (k : Nat) : Rat :=
  ((List.range k).map (crossedAt n w t₀ S)).sum

theorem upTo_succ {n : Nat} (w : Fin n → Fin n → Rat) (t₀ : Fin n → Rat) (S : Fin n → Bool) (k : Nat) :
    upTo w t₀ S (k + 1) = upTo w t₀ S k + crossedAt n w t₀ S k := by
  unfold upTo
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

theorem upTo_mono {n : Nat} (w : Fin n → Fin n → Rat) (hw : ∀ i j, 0 ≤ w i j) (t₀ : Fin n → Rat)
    (h₀ : ∀ j, 0 ≤ t₀ j) (S : Fin n → Bool) (k d : Nat) : upTo w t₀ S k ≤ upTo w t₀ S (k + d) := by
  induction d with
  | zero => exact Rat.le_refl
  | succ d ih =>
    rw [← Nat.add_assoc, upTo_succ]
    have := crossedAt_nonneg w hw t₀ h₀ S (k + d)
    grind

/-- After any number of steps, S holds at most what it started with, plus what crossed in. -/
theorem held_after {n : Nat} (w : Fin n → Fin n → Rat) (hw : ∀ i j, 0 ≤ w i j) (t₀ : Fin n → Rat)
    (h₀ : ∀ j, 0 ≤ t₀ j) (S : Fin n → Bool) (k : Nat) :
    held n S (after n w t₀ k) ≤ held n S t₀ + upTo w t₀ S k := by
  induction k with
  | zero => show held n S t₀ ≤ held n S t₀ + ((List.range 0).map (crossedAt n w t₀ S)).sum; simp; grind
  | succ k ih =>
    have := held_step w hw (after n w t₀ k) (after_nonneg w hw t₀ h₀ k) S
    rw [upTo_succ]
    have hk : held n S (after n w t₀ (k + 1)) = held n S (step n w (after n w t₀ k)) := rfl
    have hc : crossedAt n w t₀ S k =
        total n (fun i => if S i then 0 else total n (fun j => if S j then flow n w (after n w t₀ k) i j else 0)) :=
      rfl
    grind

theorem held_final {n : Nat} (w : Fin n → Fin n → Rat) (t₀ : Fin n → Rat) (S : Fin n → Bool) (steps : Nat) :
    held n S (final n w t₀ steps) =
      (1 / 2) * (held n S (after n w t₀ steps) + held n S (after n w t₀ (steps - 1))) := by
  unfold held
  rw [total_eq, total_eq, total_eq, ← sumL_add, ← sumL_mul_left]
  exact sumL_congr _ _ _ (fun j => by by_cases hs : S j <;> simp [hs, final] <;> grind)

/-- The count: accounts of S at L or above, times L, at most what S holds. -/
theorem count_le {n : Nat} (l : List (Fin n)) (S : Fin n → Bool) (f : Fin n → Rat) (hf : ∀ j, 0 ≤ f j) (L : Rat)
    (hL : 0 < L) : ((l.filter (fun j => S j && decide (L ≤ f j))).length : Rat) * L ≤
      sumL l (fun j => if S j then f j else 0) := by
  induction l with
  | nil => simp [sumL_nil]
  | cons a l ih =>
    rw [sumL_cons, List.filter_cons]
    by_cases hs : S a <;> by_cases hl : L ≤ f a <;> simp [hs, hl] <;> grind

theorem solves : Target := by
  intro n w t₀ S steps hw h₀
  have hfin : held n S (final n w t₀ steps) ≤ crossed n w t₀ S steps := by
    rw [held_final]
    have a := held_after w hw t₀ h₀ S steps
    have b := held_after w hw t₀ h₀ S (steps - 1)
    have m := upTo_mono w hw t₀ h₀ S (steps - 1) (steps - (steps - 1))
    have e : steps - 1 + (steps - (steps - 1)) = steps := by omega
    rw [e] at m
    have hc : crossed n w t₀ S steps = held n S t₀ + upTo w t₀ S steps := rfl
    grind
  refine ⟨hfin, fun L hL => ?_⟩
  have hf : ∀ j, 0 ≤ final n w t₀ steps j := fun j => by
    have := after_nonneg w hw t₀ h₀ steps j
    have := after_nonneg w hw t₀ h₀ (steps - 1) j
    unfold final; grind
  have := count_le (List.finRange n) S (final n w t₀ steps) hf L hL
  have hh : held n S (final n w t₀ steps) = sumL (List.finRange n) (fun j => if S j then final n w t₀ steps j else 0) :=
    rfl
  grind

/-! ### The second reading's supplements (1 December 2026) -/

/-- A sum, over a list without repeats that holds i, of what is c at i and 0 elsewhere, is c. -/
theorem sumL_single_eq {n : Nat} (l : List (Fin n)) (hl : l.Nodup) (i : Fin n) (hi : i ∈ l) (c : Rat) :
    sumL l (fun j => if i = j then c else 0) = c := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [sumL_cons]
    have hnd := List.nodup_cons.mp hl
    by_cases e : i = a
    · subst e
      have : sumL l (fun j => if i = j then c else 0) = 0 :=
        sumL_zero _ _ (fun x hx => by have : i ≠ x := fun h => hnd.1 (h ▸ hx); simp [this])
      rw [this]; simp; grind
    · have hil : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h e
        · exact h
      rw [ih hnd.2 hil]; simp [e]; grind

/-- An account hands out exactly what it has: to its friends by weight, or all of it to itself. -/
theorem out_eq {n : Nat} (w : Fin n → Fin n → Rat) (t : Fin n → Rat) (i : Fin n) :
    total n (fun j => flow n w t i j) = t i := by
  rw [total_eq]
  by_cases hW : weighed n w i = 0
  · have : ∀ j, flow n w t i j = (if i = j then t i else 0) := fun j => by simp [flow, hW]
    rw [sumL_congr _ _ _ this]
    exact sumL_single_eq _ (List.nodup_finRange n) i (List.mem_finRange i) (t i)
  · have : ∀ j, flow n w t i j = (t i / weighed n w i) * w i j := fun j => by simp only [flow, hW, if_false]; grind
    rw [sumL_congr _ _ _ this, sumL_mul_left]
    have hw' : sumL (List.finRange n) (w i) = weighed n w i := rfl
    rw [hw']
    grind

/-- Trust is conserved, globally: after any number of steps the accounts hold, in all, exactly what they started
with. No hypothesis on the weights is needed: each account hands out exactly what it has. -/
theorem conserved {n : Nat} (w : Fin n → Fin n → Rat) (t₀ : Fin n → Rat) (k : Nat) :
    total n (after n w t₀ k) = total n t₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show total n (step n w (after n w t₀ k)) = total n t₀
    unfold step
    rw [total_eq]
    have : sumL (List.finRange n) (fun j => total n (fun i => flow n w (after n w t₀ k) i j)) =
        sumL (List.finRange n) (fun i => total n (fun j => flow n w (after n w t₀ k) i j)) := sumL_comm _ _ _
    rw [this, sumL_congr _ _ _ (fun i => out_eq w (after n w t₀ k) i)]
    exact ih

/-- The bound in the code's units (trust-graph.js): masses and `crossed` divided by the mass's yardstick Y, which the
code keeps above 0 (the median of the seeds' friends' trust, or else 1 an account). For any line above 0, the accounts
of S whose mass is at the line or above, times the line, are at most crossed / Y. -/
theorem count_normalized {n : Nat} (w : Fin n → Fin n → Rat) (t₀ : Fin n → Rat) (S : Fin n → Bool) (steps : Nat)
    (hw : ∀ i j, 0 ≤ w i j) (h₀ : ∀ j, 0 ≤ t₀ j) (Y line : Rat) (hY : 0 < Y) (hline : 0 < line) :
    (((List.finRange n).filter (fun j => S j && decide (line ≤ final n w t₀ steps j / Y))).length : Rat) * line ≤
      crossed n w t₀ S steps / Y := by
  have hLY : 0 < line * Y := Rat.mul_pos hline hY
  have main := (solves n w t₀ S steps hw h₀).2 (line * Y) hLY
  have hsame : (List.finRange n).filter (fun j => S j && decide (line ≤ final n w t₀ steps j / Y)) =
      (List.finRange n).filter (fun j => S j && decide (line * Y ≤ final n w t₀ steps j)) := by
    apply List.filter_congr
    intro j _
    have hiff : line ≤ final n w t₀ steps j / Y ↔ line * Y ≤ final n w t₀ steps j := by
      constructor
      · intro h
        have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hY)
        have e : final n w t₀ steps j / Y * Y = final n w t₀ steps j := by grind
        grind
      · intro h
        have hinv : 0 ≤ Y⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hY)
        have := Rat.mul_le_mul_of_nonneg_right h hinv
        have e1 : line * Y * Y⁻¹ = line := by grind
        have e2 : final n w t₀ steps j * Y⁻¹ = final n w t₀ steps j / Y := by rw [Rat.div_def]
        grind
    by_cases hs : S j <;> simp [hs, hiff]
  rw [hsame]
  have hinv : 0 ≤ Y⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hY)
  have := Rat.mul_le_mul_of_nonneg_right main hinv
  have e1 : ((List.filter (fun j => S j && decide (line * Y ≤ final n w t₀ steps j)) (List.finRange n)).length : Rat) *
      (line * Y) * Y⁻¹ = ((List.filter (fun j => S j && decide (line * Y ≤ final n w t₀ steps j)) (List.finRange n)).length : Rat) * line := by
    grind
  have e2 : crossed n w t₀ S steps * Y⁻¹ = crossed n w t₀ S steps / Y := by rw [Rat.div_def]
  grind

end IRL.Targets.OP014

#print axioms IRL.Targets.OP014.solves
#print axioms IRL.Targets.OP014.conserved
#print axioms IRL.Targets.OP014.count_normalized
