import Irl

/-!
Audit restatement, written independently from the code: in version 2, any number of tags made under one hash key
and fresh pads leave every hash key equally possible (src/tetelestai/mac.js `tagOf`; pad.js `authOnce`, version 2).
-/

namespace IRL.Audit.OP011

open Irl

variable {F : Type} [SimpleField F] [DecidableEq F]

/-- mac.js `tagOf(k, r, message)`: `h = 0; for (b of blocks) h = (h + b)·k; return h + r`
(`Irl.hornerFold k 0 bs` is that loop). -/
def tagOf (k r : F) (bs : List F) : F := hornerFold k 0 bs + r

/-- The tags of a run of statements under one hash key k and one pad each, in order: what `authOnce` sends in
version 2 (`key = concat(book.hashKey(book.side), bytes)`, `bytes` the next 16 unused bytes of the book). -/
def tagsOf (k : F) (stmts : List (List F)) (pads : List F) : List F :=
  List.zipWith (fun bs r => tagOf k r bs) stmts pads

/-- Every sequence of m pads, each pad any element of the field, chosen independently (the book's bytes are random,
and `take` never hands out the same bytes twice): `elems`^m. -/
def padSeqs (elems : List F) : Nat → List (List F)
  | 0 => [[]]
  | m + 1 => elems.flatMap (fun r => (padSeqs elems m).map (fun rest => r :: rest))

/-- Over any finite field listed without repeats: for any statements, any list of tags, one per statement, and any
hash key k, exactly one of the |F|^m pad sequences gives those tags under k. So the tags seen are as likely under
one hash key as under another. -/
def Statement : Prop :=
  ∀ (F : Type) [SimpleField F] [DecidableEq F] (elems : List F),
    PairwiseNeq elems →
    (∀ x : F, x ∈ elems) →
    ∀ (stmts : List (List F)) (tags : List F),
      tags.length = stmts.length →
      ∀ k : F,
        ((padSeqs elems stmts.length).filter (fun pads => decide (tagsOf k stmts pads = tags))).length = 1

/-! Non-vacuity, in GF(2) (`Irl`'s `SimpleField Bool`). -/

example : PairwiseNeq [false, true] ∧ ∀ x : Bool, x ∈ [false, true] :=
  ⟨⟨by decide, ⟨by decide, trivial⟩⟩, by decide⟩

/-- Two statements, tags [1, 0], hash key 1: exactly one of the four pad pairs fits. -/
example :
    ((padSeqs [false, true] 2).filter
      (fun pads => decide (tagsOf true [[true, true], [true]] pads = [true, false]))).length = 1 := by decide

/-- Without one tag per statement the count is not 1 (so that hypothesis is needed). -/
example :
    ((padSeqs [false, true] 1).filter
      (fun pads => decide (tagsOf true [[true]] pads = ([] : List Bool)))).length = 0 := by decide

end IRL.Audit.OP011
