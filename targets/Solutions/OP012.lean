/-
IRL-012 solved: detecting, not voting (docs/open-problems.md#irl-012). The untouched group (s, 0, 0) passes the check
at every x, so the search always stops at some group, and it puts back a wrong message only where a group whose
message isn't s passes first. Each such group passes for at most d + 1 values of x (amd_offset_root_bound, F6.5), and
a group whose message is s puts back s whatever its shifts. A union over the groups gives (number of groups) · (d + 1).
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP012
open Irl

variable {F : Type} [SimpleField F] [DecidableEq F]

/-- A group that would put back a wrong message here: its message isn't s, and it passes the check at x. -/
def wrongPass (s : List F) (g : List F × F × F) (x : F) : Bool :=
  decide (g.1 ≠ s) && amdPasses s g.1 g.2.1 g.2.2 x

/-- The untouched group passes at every x: its encoding is the true one. -/
theorem untouched_passes (s : List F) (x : F) : amdPasses s s 0 0 x = true := by
  unfold amdPasses
  exact decide_eq_true (by rw [sf_add_zero, sf_add_zero])

/-- Where the search puts back something other than s, some group puts back a wrong message there. -/
theorem wrong_has_witness (s : List F) (groups : List (List F × F × F)) (hin : (s, 0, 0) ∈ groups) (x : F)
    (h : firstPassing s groups x ≠ some s) : ∃ g ∈ groups, wrongPass s g x = true := by
  unfold firstPassing at h
  cases hf : groups.find? (fun g => amdPasses s g.1 g.2.1 g.2.2 x) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (untouched_passes s x) (hf _ hin)
  | some g =>
    rw [hf] at h
    have hg : g.1 ≠ s := fun e => h (by simp [e])
    have hp := List.find?_some hf
    refine ⟨g, List.mem_of_find?_eq_some hf, ?_⟩
    unfold wrongPass
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hg, hp⟩

/-- Every element P keeps is kept by A or by "P and not A". -/
theorem filter_length_split {α : Type} (P A : α → Bool) (xs : List α) :
    (xs.filter P).length ≤ (xs.filter A).length + (xs.filter (fun x => P x && !A x)).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rcases hP : P a <;> rcases hA : A a <;> simp [hP, hA] <;> omega

/-- The union bound: if whatever P keeps is kept by some group's Q, and each Q keeps at most m, P keeps at most
(number of groups) · m. -/
theorem union_bound {α β : Type} (Q : β → α → Bool) (m : Nat) (xs : List α) :
    ∀ (groups : List β) (P : α → Bool),
      (∀ x ∈ xs, P x = true → ∃ g ∈ groups, Q g x = true) →
      (∀ g ∈ groups, (xs.filter (Q g)).length ≤ m) →
      (xs.filter P).length ≤ groups.length * m
  | [], P, hcover, _ => by
    have hnil : xs.filter P = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx hP
      obtain ⟨g, hg, _⟩ := hcover x hx hP
      exact absurd hg (by simp)
    simp [hnil]
  | g :: gs, P, hcover, hbound => by
    have hsplit := filter_length_split P (Q g) xs
    have hrest := union_bound Q m xs gs (fun x => P x && !Q g x)
      (by
        intro x hx hPx
        rw [Bool.and_eq_true] at hPx
        obtain ⟨g', hg', hq⟩ := hcover x hx hPx.1
        rcases List.mem_cons.mp hg' with e | hmem
        · subst e
          simp [hq] at hPx
        · exact ⟨g', hmem, hq⟩)
      (fun g' hg' => hbound g' (List.mem_cons_of_mem _ hg'))
    have hg := hbound g (by simp)
    rw [List.length_cons, Nat.succ_mul]
    generalize gs.length * m = k at hrest ⊢
    omega

theorem solves : Target := by
  intro F _ _ char2 d hodd s hs groups hlen hin xs hpw
  apply union_bound (wrongPass s) (d + 1) xs groups
  · intro x _ hx
    exact wrong_has_witness s groups hin x (of_decide_eq_true hx)
  · intro g hg
    by_cases e : g.1 = s
    · have hnil : xs.filter (wrongPass s g) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x _
        simp [wrongPass, e]
      simp [hnil]
    · have hsame : xs.filter (wrongPass s g) = xs.filter (amdPasses s g.1 g.2.1 g.2.2) := by
        apply List.filter_congr
        intro x _
        simp [wrongPass, e]
      rw [hsame]
      exact amd_offset_root_bound char2 d hodd s g.1 hs (hlen g hg) g.2.1 g.2.2 (fun h => e h.1) _
        (pairwiseNeq_filter _ xs hpw)
        (fun x hx => by
          have h := (List.mem_filter.mp hx).2
          unfold amdPasses at h
          exact of_decide_eq_true h)

/-- Each group whose message isn't s passes for at most d + 1 values of x (amd_offset_root_bound); one whose message
is s never puts back a wrong message. -/
theorem wrong_group_bound {d : Nat} (char2 : ∀ b : F, b + b = 0) (hodd : d % 2 = 1) (s : List F) (hs : s.length = d)
    (g : List F × F × F) (hg : g.1.length = d) (xs : List F) (hpw : PairwiseNeq xs) :
    (xs.filter (wrongPass s g)).length ≤ d + 1 := by
  by_cases e : g.1 = s
  · have hnil : xs.filter (wrongPass s g) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      simp [wrongPass, e]
    simp [hnil]
  · have hsame : xs.filter (wrongPass s g) = xs.filter (amdPasses s g.1 g.2.1 g.2.2) := by
      apply List.filter_congr
      intro x _
      simp [wrongPass, e]
    rw [hsame]
    exact amd_offset_root_bound char2 d hodd s g.1 hs hg g.2.1 g.2.2 (fun h => e h.1) _
      (pairwiseNeq_filter _ xs hpw)
      (fun x hx => by
        have h := (List.mem_filter.mp hx).2
        unfold amdPasses at h
        exact of_decide_eq_true h)

/-- The second reading's supplement (1 December 2026): whatever order the groups are tried in, and whatever else the
code checks so long as those checks only refuse or choose among the groups that passed (code that changed or replaced
what a group put back would need its own argument), a wrong message can come back only where some group whose message
isn't s passes the AMD check; the values of x where any such group passes number at most (number of groups) · (d + 1).
No untouched group is needed. -/
theorem any_wrong_passes (char2 : ∀ b : F, b + b = 0) (d : Nat) (hodd : d % 2 = 1) (s : List F) (hs : s.length = d)
    (groups : List (List F × F × F)) (hlen : ∀ g ∈ groups, g.1.length = d) (xs : List F) (hpw : PairwiseNeq xs) :
    (xs.filter (fun x => groups.any (fun g => wrongPass s g x))).length ≤ groups.length * (d + 1) := by
  apply union_bound (wrongPass s) (d + 1) xs groups
  · intro x _ hx
    obtain ⟨g, hg, hw⟩ := List.any_eq_true.mp hx
    exact ⟨g, hg, hw⟩
  · intro g hg
    exact wrong_group_bound char2 hodd s hs g (hlen g hg) xs hpw

end IRL.Targets.OP012

#print axioms IRL.Targets.OP012.solves
#print axioms IRL.Targets.OP012.any_wrong_passes
