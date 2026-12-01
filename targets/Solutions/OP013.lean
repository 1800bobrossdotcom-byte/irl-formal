/-
IRL-013 solved: one tab at a time, saved before it's sent (docs/open-problems.md#irl-013). An invariant holds in every
state the phone can reach under the two rules: the saved record keeps the starting one and every range sent; a tab
with the book open holds the lock (so at most one does), its record keeps the saved one, and equals it while saved; a
range taken and not sent is in its tab's record, inside this side's spendable part, and apart from everything sent and
from the starting record. Sending moves that range into the sent list, so what's sent stays pairwise apart.
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP013
open IRL.Targets.OP009

/-- Every range of a is in b. -/
def Sub (a b : List Range) : Prop := ∀ q ∈ a, q ∈ b

theorem put_same (tabs : Nat → Tab) (i : Nat) (t : Tab) : put tabs i t i = t := by simp [put]

theorem put_other (tabs : Nat → Tab) {i j : Nat} (t : Tab) (h : j ≠ i) : put tabs i t j = tabs j := by
  simp [put, h]

/-- What `free` gives: the range is inside, and apart from every range in the record. -/
theorem of_free {len version : Nat} {used : List Range} {start stop : Nat} {who : Side}
    (h : free len version used start stop who = true) :
    Inside len version ⟨start, stop, who⟩ ∧ ∀ q ∈ used, Apart ⟨start, stop, who⟩ q := by
  simp only [free, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hlow, hhigh⟩, hlt⟩, hall⟩ := h
  exact ⟨⟨hlow, hlt, hhigh⟩, fun q hq => hall q hq⟩

/-- The invariant. -/
structure Inv (len version : Nat) (side : Side) (d₀ : List Range) (w : World) : Prop where
  base : Sub d₀ w.disk
  sentSaved : Sub w.sent w.disk
  sentApart : w.sent.Pairwise Apart
  sentOk : ∀ r ∈ w.sent, Inside len version r ∧ r.who = side ∧ ∀ q ∈ d₀, Apart r q
  quiet : ∀ j, (w.tabs j).mem = none → (w.tabs j).pending = none
  holder : ∀ j m, (w.tabs j).mem = some m →
    w.lock = some j ∧ Sub w.disk m ∧ ((w.tabs j).saved = true → Sub m w.disk)
  pend : ∀ j r, (w.tabs j).pending = some r → ∃ m, (w.tabs j).mem = some m ∧ r ∈ m ∧
    Inside len version r ∧ r.who = side ∧ (∀ q ∈ w.sent, Apart r q) ∧ ∀ q ∈ d₀, Apart r q

theorem inv_start (len version : Nat) (side : Side) (d₀ : List Range) : Inv len version side d₀ (start d₀) where
  base := fun _ h => h
  sentSaved := fun _ h => by simp [start] at h
  sentApart := List.Pairwise.nil
  sentOk := fun _ h => by simp [start] at h
  quiet := fun _ _ => rfl
  holder := fun _ _ h => by simp [start, closed] at h
  pend := fun _ _ h => by simp [start, closed] at h

/-- A tab other than the lock's holder has the book closed, so it has nothing pending either. -/
theorem other_closed {len version : Nat} {side : Side} {d₀ : List Range} {w : World} (hi : Inv len version side d₀ w)
    {i j : Nat} (hl : w.lock = some i) (hj : j ≠ i) : (w.tabs j).mem = none ∧ (w.tabs j).pending = none := by
  have hm : (w.tabs j).mem = none := by
    cases h : (w.tabs j).mem with
    | none => rfl
    | some m =>
      have := (hi.holder j m h).1
      rw [hl] at this
      exact absurd (Option.some.inj this).symm hj
  exact ⟨hm, hi.quiet j hm⟩

theorem inv_move {len version : Nat} {side : Side} {d₀ : List Range} {w w' : World}
    (hi : Inv len version side d₀ w) (hm : Move ⟨true, true⟩ len version side w w') : Inv len version side d₀ w' := by
  cases hm with
  | openTab i hclosed hfree =>
    have hlock : w.lock = none := hfree rfl
    -- every tab is closed: an open one would hold the lock
    have allClosed : ∀ j, (w.tabs j).mem = none := by
      intro j
      cases h : (w.tabs j).mem with
      | none => rfl
      | some m => have := (hi.holder j m h).1; rw [hlock] at this; exact absurd this (by simp)
    refine ⟨hi.base, hi.sentSaved, hi.sentApart, hi.sentOk, ?_, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst e; simp [put_same]
      · simp only [put_other _ _ e] at hj ⊢; exact hi.quiet j hj
    · intro j m hj
      by_cases e : j = i
      · subst e
        simp only [put_same, Option.some.injEq] at hj
        subst hj
        exact ⟨rfl, fun _ h => h, fun _ _ h => h⟩
      · simp only [put_other _ _ e] at hj; rw [allClosed j] at hj; exact absurd hj (by simp)
    · intro j r hj
      by_cases e : j = i
      · subst e; simp [put_same] at hj
      · simp only [put_other _ _ e] at hj
        rw [hi.quiet j (allClosed j)] at hj; exact absurd hj (by simp)
  | take i m start stop hh hnone hf =>
    obtain ⟨hmem, hlock⟩ := hh
    have hlock := hlock rfl
    obtain ⟨hinside, hapart⟩ := of_free hf
    obtain ⟨_, hdm, _⟩ := hi.holder i m hmem
    refine ⟨hi.base, hi.sentSaved, hi.sentApart, hi.sentOk, ?_, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst e; simp [put_same] at hj
      · simp only [put_other _ _ e] at hj ⊢; exact hi.quiet j hj
    · intro j m' hj
      by_cases e : j = i
      · subst e
        simp only [put_same, Option.some.injEq] at hj
        subst hj
        exact ⟨hlock, fun q hq => List.mem_append_left _ (hdm q hq), fun h => by simp [put_same] at h⟩
      · simp only [put_other _ _ e] at hj ⊢; exact hi.holder j m' hj
    · intro j r hj
      by_cases e : j = i
      · subst e
        simp only [put_same, Option.some.injEq] at hj
        subst hj
        refine ⟨m ++ [⟨start, stop, side⟩], by simp [put_same], by simp, hinside, rfl, ?_, ?_⟩
        · intro q hq; exact hapart q (hdm q (hi.sentSaved q hq))
        · intro q hq; exact hapart q (hdm q (hi.base q hq))
      · simp only [put_other _ _ e] at hj ⊢; exact hi.pend j r hj
  | note i m start stop who hh hf =>
    obtain ⟨hmem, hlock⟩ := hh
    have hlock := hlock rfl
    obtain ⟨_, hdm, _⟩ := hi.holder i m hmem
    refine ⟨hi.base, hi.sentSaved, hi.sentApart, hi.sentOk, ?_, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst e; simp [put_same] at hj
      · simp only [put_other _ _ e] at hj ⊢; exact hi.quiet j hj
    · intro j m' hj
      by_cases e : j = i
      · subst e
        simp only [put_same, Option.some.injEq] at hj
        subst hj
        exact ⟨hlock, fun q hq => List.mem_append_left _ (hdm q hq), fun h => by simp [put_same] at h⟩
      · simp only [put_other _ _ e] at hj ⊢; exact hi.holder j m' hj
    · intro j r hj
      by_cases e : j = i
      · subst e
        simp only [put_same] at hj
        obtain ⟨m₀, hm₀, hr, rest⟩ := hi.pend j r hj
        rw [hmem] at hm₀
        cases hm₀
        exact ⟨m ++ [⟨start, stop, who⟩], by simp [put_same], List.mem_append_left _ hr, rest⟩
      · simp only [put_other _ _ e] at hj ⊢; exact hi.pend j r hj
  | save i m hh =>
    obtain ⟨hmem, hlock⟩ := hh
    have hlock := hlock rfl
    obtain ⟨_, hdm, _⟩ := hi.holder i m hmem
    refine ⟨fun q hq => hdm q (hi.base q hq), fun q hq => hdm q (hi.sentSaved q hq), hi.sentApart, hi.sentOk,
      ?_, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst e; simp only [put_same] at hj ⊢; exact hi.quiet j hj
      · simp only [put_other _ _ e] at hj ⊢; exact hi.quiet j hj
    · intro j m' hj
      by_cases e : j = i
      · subst e
        simp only [put_same] at hj
        rw [hmem, Option.some.injEq] at hj
        subst hj
        exact ⟨hlock, fun _ h => h, fun _ _ h => h⟩
      · simp only [put_other _ _ e] at hj
        rw [(other_closed hi hlock e).1] at hj; exact absurd hj (by simp)
    · intro j r hj
      by_cases e : j = i
      · subst e; simp only [put_same] at hj ⊢; exact hi.pend j r hj
      · simp only [put_other _ _ e] at hj ⊢; exact hi.pend j r hj
  | send i r hp hsaved =>
    have hsaved := hsaved rfl
    obtain ⟨m, hmem, hrm, hinside, hwho, hsent, hbase⟩ := hi.pend i r hp
    obtain ⟨hlock, _, hmd⟩ := hi.holder i m hmem
    have hrd : r ∈ w.disk := hmd hsaved r hrm
    refine ⟨hi.base, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hi.sentSaved q hq
      · rw [List.mem_singleton.mp hq]; exact hrd
    · refine List.pairwise_append.mpr ⟨hi.sentApart, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton.mp hb]
      exact (hsent a ha).symm
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hi.sentOk q hq
      · rw [List.mem_singleton.mp hq]; exact ⟨hinside, hwho, hbase⟩
    · intro j hj
      by_cases e : j = i
      · subst e; simp [put_same]
      · simp only [put_other _ _ e] at hj ⊢; exact hi.quiet j hj
    · intro j m' hj
      by_cases e : j = i
      · subst e
        simp only [put_same] at hj ⊢
        exact hi.holder j m' hj
      · simp only [put_other _ _ e] at hj ⊢; exact hi.holder j m' hj
    · intro j r' hj
      by_cases e : j = i
      · subst e; simp [put_same] at hj
      · simp only [put_other _ _ e] at hj
        rw [(other_closed hi hlock e).2] at hj; exact absurd hj (by simp)
  | closeTab i =>
    refine ⟨hi.base, hi.sentSaved, hi.sentApart, hi.sentOk, ?_, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst e; simp [put_same, closed]
      · simp only [put_other _ _ e] at hj ⊢; exact hi.quiet j hj
    · intro j m hj
      by_cases e : j = i
      · subst e; simp [put_same, closed] at hj
      · simp only [put_other _ _ e] at hj ⊢
        obtain ⟨hl, rest⟩ := hi.holder j m hj
        refine ⟨?_, rest⟩
        rw [hl]
        have : (some j = some i) = False := by simp [e]
        simp [this]
    · intro j r hj
      by_cases e : j = i
      · subst e; simp [put_same, closed] at hj
      · simp only [put_other _ _ e] at hj ⊢; exact hi.pend j r hj
  | stop =>
    refine ⟨hi.base, hi.sentSaved, hi.sentApart, hi.sentOk, fun _ _ => rfl, ?_, ?_⟩
    · intro j m hj; simp [closed] at hj
    · intro j r hj; simp [closed] at hj

theorem inv_runs {len version : Nat} {side : Side} {d₀ : List Range} {u w : World}
    (hr : Runs ⟨true, true⟩ len version side u w) (hu : Inv len version side d₀ u) : Inv len version side d₀ w := by
  induction hr with
  | refl => exact hu
  | tail _ _ _ hm ih => exact inv_move ih hm

theorem solves : Target := by
  intro len version side d₀ w hr
  have hi := inv_runs hr (inv_start len version side d₀)
  exact ⟨hi.sentApart, hi.sentOk⟩

/-- The second reading's supplement (1 December 2026): under the two rules, every range sent is in the saved record.
Sending waits for the save, and the saved record only grows while a tab holds the lock. -/
theorem sent_saved (len version : Nat) (side : Side) (d₀ : List Range) (w : World)
    (hr : Runs ⟨true, true⟩ len version side (start d₀) w) : ∀ r ∈ w.sent, r ∈ w.disk :=
  (inv_runs hr (inv_start len version side d₀)).sentSaved

end IRL.Targets.OP013

#print axioms IRL.Targets.OP013.solves
#print axioms IRL.Targets.OP013.sent_saved
