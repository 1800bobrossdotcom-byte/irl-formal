/-
IRL-005 solved: mixSources is uniform if any one source is (docs/open-problems.md#irl-005). A corollary of the pad's
count (Irl/Pad.lean, pad_count: of the 2^n words x exactly one has y XOR x = z), summed over the other source's
outcomes. Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP005
open Irl

/-- Counting the pairs (x, y) with x XOR y = z: for each y, the x that give z. -/
theorem count_pairs (L ys : List Nat) (z : Nat) :
    (L.flatMap (fun x => ys.map (fun y => x ^^^ y))).count z =
      (ys.map (fun y => (L.filter (fun x => decide (y ^^^ x = z))).length)).sum := by
  induction L with
  | nil =>
    simp only [List.flatMap_nil, List.count_nil, List.filter_nil, List.length_nil]
    induction ys with
    | nil => rfl
    | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; omega
  | cons x L ih =>
    rw [List.flatMap_cons, List.count_append, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons, List.count_cons, List.filter_cons] at ihy ⊢
      rw [Nat.xor_comm x y]
      by_cases h : y ^^^ x = z <;> simp [h] at ihy ⊢ <;> omega

theorem solves : Target := by
  intro n ys z hys hz
  rw [count_pairs]
  have hone : ∀ y ∈ ys, ((List.range (2 ^ n)).filter (fun x => decide (y ^^^ x = z))).length = 1 :=
    fun y hy => pad_count n y z (hys y hy) hz
  clear hys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [hone y List.mem_cons_self, ih (fun y' hy' => hone y' (List.mem_cons_of_mem y hy'))]
    omega

end IRL.Targets.OP005

#print axioms IRL.Targets.OP005.solves
