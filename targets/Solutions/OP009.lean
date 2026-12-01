/-
IRL-009 solved: the key book never spends a byte twice (docs/open-problems.md#irl-009). Every range pad.js records is
added under `free`, which asks that it be inside its side's spendable part and apart from every range already there;
so by induction on the changes, what's added from any saved record stays apart from that record and from itself.
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP009

theorem apart_symm {r q : Range} (h : Apart r q) : Apart q r := h.symm

/-- What `free` gives: the range is inside, and apart from every range recorded. -/
theorem of_free {len version : Nat} {used : List Range} {start stop : Nat} {who : Side}
    (h : free len version used start stop who = true) :
    Inside len version ⟨start, stop, who⟩ ∧ ∀ q ∈ used, Apart ⟨start, stop, who⟩ q := by
  simp only [free, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hlow, hhigh⟩, hlt⟩, hall⟩ := h
  exact ⟨⟨hlow, hlt, hhigh⟩, fun q hq => hall q hq⟩

theorem solves : Target := by
  intro len version u₀ u hs
  induction hs with
  | refl => exact ⟨[], by simp, by simp, by simp, List.Pairwise.nil⟩
  | tail v w _ hstep ih =>
    obtain ⟨added, rfl, hin, hold, hpair⟩ := ih
    cases hstep with
    | same => exact ⟨added, rfl, hin, hold, hpair⟩
    | add start stop who hfree =>
      obtain ⟨hinside, hapart⟩ := of_free hfree
      refine ⟨added ++ [⟨start, stop, who⟩], by simp, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hin r hr
        · rw [List.mem_singleton.mp hr]; exact hinside
      · intro r hr q hq
        rcases List.mem_append.mp hr with hr | hr
        · exact hold r hr q hq
        · rw [List.mem_singleton.mp hr]; exact hapart q (List.mem_append_left _ hq)
      · refine List.pairwise_append.mpr ⟨hpair, List.pairwise_singleton _ _, ?_⟩
        intro r hr q hq
        rw [List.mem_singleton.mp hq]
        exact apart_symm (hapart r (List.mem_append_right _ hr))

end IRL.Targets.OP009

#print axioms IRL.Targets.OP009.solves
