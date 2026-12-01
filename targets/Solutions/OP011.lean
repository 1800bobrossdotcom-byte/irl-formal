/-
IRL-011 solved: with pads used once, the tags of any number of version-2 statements say nothing about the hash key
(docs/open-problems.md#irl-011). For the first statement exactly one pad gives its tag (pads_one, Irl/OneTime.lean),
and for the rest, by induction, exactly one list of pads; so exactly one list of pads in all, whatever the key.
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP011
open Irl

variable {F : Type} [SimpleField F] [DecidableEq F]

theorem filter_false_length {α : Type} (l : List α) : (l.filter (fun _ => false)).length = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

/-- The pad lists that start with one pad of `pads` and go on with one of `L`, filtered by the tags: the first pad's
count times the rest's. -/
theorem count_split (k : F) (bs : List F) (stmts : List (List F)) (t : F) (tags : List F) (L : List (List F)) :
    ∀ pads : List F,
      ((pads.flatMap (fun r => L.map (fun rs => r :: rs))).filter
          (fun v => decide (tagsOf k (bs :: stmts) v = t :: tags))).length =
        (pads.filter (fun r => decide (hornerFold k 0 bs + r = t))).length *
          (L.filter (fun rs => decide (tagsOf k stmts rs = tags))).length
  | [] => by simp
  | r :: pads => by
    rw [List.flatMap_cons, List.filter_append, List.length_append, count_split k bs stmts t tags L pads,
      List.filter_map, List.length_map]
    have hfun : ((fun v => decide (tagsOf k (bs :: stmts) v = t :: tags)) ∘ fun rs => r :: rs) =
        fun rs => decide (hornerFold k 0 bs + r = t) && decide (tagsOf k stmts rs = tags) := by
      funext rs
      simp [tagsOf]
    rw [hfun]
    by_cases h : hornerFold k 0 bs + r = t
    · simp only [h, decide_true, Bool.true_and, List.filter_cons, ite_true, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · simp only [h, decide_false, Bool.false_and, List.filter_cons, filter_false_length, Nat.zero_add]
      simp

theorem solves : Target := by
  intro F _ _ pads hp hall stmts
  induction stmts with
  | nil =>
    intro tags htags k
    have : tags = [] := List.eq_nil_of_length_eq_zero htags
    subst this
    simp [padVectors, tagsOf]
  | cons bs stmts ih =>
    intro tags htags k
    match tags, htags with
    | t :: tags, htags =>
      have hlen : tags.length = stmts.length := by simpa using htags
      simp only [List.length_cons, padVectors]
      rw [count_split k bs stmts t tags (padVectors pads stmts.length) pads, ih tags hlen k, pads_one pads hp hall]

end IRL.Targets.OP011

#print axioms IRL.Targets.OP011.solves
