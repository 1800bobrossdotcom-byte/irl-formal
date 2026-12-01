/-
The audit of IRL-011 (formal/targets/Audit/OP011.lean, written by a reader who hadn't seen the register's statement)
follows from the register's solution: the two count the same pad lists, written two ways.
-/
import Irl
import «Targets»
import Solutions.OP011
import Audit.OP011

namespace IRL.AuditProofs.OP011
open Irl

/-- The audit's tags (a zip) are the register's (a recursion). -/
theorem tags_eq {F : Type} [SimpleField F] (k : F) : ∀ (stmts : List (List F)) (pads : List F),
    IRL.Audit.OP011.tagsOf k stmts pads = IRL.Targets.OP011.tagsOf k stmts pads
  | [], _ => by simp [IRL.Audit.OP011.tagsOf, IRL.Targets.OP011.tagsOf]
  | _ :: _, [] => by simp [IRL.Audit.OP011.tagsOf, IRL.Targets.OP011.tagsOf]
  | bs :: stmts, r :: pads => by
    have ih := tags_eq k stmts pads
    simp only [IRL.Audit.OP011.tagsOf, IRL.Targets.OP011.tagsOf, List.zipWith_cons_cons,
      IRL.Audit.OP011.tagOf] at ih ⊢
    rw [ih]

/-- The audit's pad lists are the register's. -/
theorem pads_eq {F : Type} (elems : List F) : ∀ m, IRL.Audit.OP011.padSeqs elems m = IRL.Targets.OP011.padVectors elems m
  | 0 => rfl
  | m + 1 => by
    simp only [IRL.Audit.OP011.padSeqs, IRL.Targets.OP011.padVectors, pads_eq elems m]

theorem holds : IRL.Audit.OP011.Statement := by
  intro F _ _ elems hpw hall stmts tags hlen k
  rw [pads_eq]
  simp only [tags_eq]
  exact IRL.Targets.OP011.solves F elems hpw hall stmts tags hlen k

end IRL.AuditProofs.OP011

#print axioms IRL.AuditProofs.OP011.holds
