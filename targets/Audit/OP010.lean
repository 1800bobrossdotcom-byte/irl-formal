import Irl

/-!
Audit restatement, written independently from the code: version 2's recycled hash key after failed forgery tries
(src/tetelestai/mac.js `tagOf`; src/tetelestai/pad.js `authOnce`, `checkOnce`, version 2).
-/

namespace IRL.Audit.OP010

open Irl

variable {F : Type} [SimpleField F] [DecidableEq F]

/-- mac.js `tagOf(k, r, message)`: `h = 0; for (b of blocks) h = (h + b)·k; return h + r`
(`Irl.hornerFold k 0 bs` is that loop). -/
def tagOf (k r : F) (bs : List F) : F := hornerFold k 0 bs + r

/-- One forgery try in version 2. The forger saw a statement (blocks `seen`) with its tag `seenTag`, made by
`authOnce` under the side's hash key and that statement's own pad; the try is an envelope naming the same offset (so
`checkOnce` reads the same pad: pad.js lets a try name only a pad on the sender's grid), with blocks `forged` and tag
`forgedTag`. -/
structure Try (F : Type) where
  seen : List F
  seenTag : F
  forged : List F
  forgedTag : F

/-- The pad at the try's offset, if the hash key is k: the one r with `tagOf k r seen = seenTag`. -/
def padUnder (k : F) (τ : Try F) : F := τ.seenTag - hornerFold k 0 τ.seen

/-- Whether `checkOnce` accepts the try when the hash key is k: `verifyOnce(key, body, tag)` with
key = k ‖ pad, that is `tagOf k pad forged = forgedTag`. -/
def accepts (k : F) (τ : Try F) : Bool := decide (tagOf k (padUnder k τ) τ.forged = τ.forgedTag)

/-- A try that is not the seen statement sent again with its own tag. What `blocksOf` gives two different messages:
block lists of the same length that differ, or different last blocks (the length block); or else the tag was changed.
(`getLastD 0`: `blocksOf` never returns an empty list, so the default is never used on real statements.) -/
def Try.Differs (τ : Try F) : Prop :=
  (τ.seen.length = τ.forged.length ∧ τ.seen ≠ τ.forged) ∨
  τ.seen.getLastD 0 ≠ τ.forged.getLastD 0 ∨
  τ.forgedTag ≠ τ.seenTag

/-- max(L, L′): the larger block count of the try's statement and the statement it modifies. -/
def Try.blocks (τ : Try F) : Nat := max τ.seen.length τ.forged.length

/-- The keys no failed try has ruled out: a failed try rules out exactly the keys under which `checkOnce` would have
accepted it. -/
def survivors (keys : List F) (failed : List (Try F)) : List F :=
  keys.filter (fun k => failed.all (fun τ => !accepts k τ))

/-- The chance the next try is accepted, with k uniform over the surviving keys. -/
def acceptProbability (keys : List F) (failed : List (Try F)) (next : Try F) : Rat :=
  (((survivors keys failed).filter (fun k => accepts k next)).length : Rat) / ((survivors keys failed).length : Rat)

/-- Σᵢ max(Lᵢ, Lᵢ′) over the failed tries. -/
def ruledOutAtMost (failed : List (Try F)) : Nat := (failed.map Try.blocks).foldl (· + ·) 0

/-- Over any field and any duplicate-free list of keys: after failed tries that between them can rule out fewer keys
than there are (in the code at most 2^16 tries a side, FAILURES_PER_SIDE, each of under 2^29 blocks, against 2^128
keys), the next try is accepted with probability at most max(L, L′) / (|K| − Σᵢ max(Lᵢ, Lᵢ′)). Every try, failed or
next, is a real forgery (`Differs`), as any refused or forged statement is. -/
def Statement : Prop :=
  ∀ (F : Type) [SimpleField F] [DecidableEq F] (keys : List F),
    PairwiseNeq keys →
    ∀ (failed : List (Try F)) (next : Try F),
      (∀ τ ∈ failed, τ.Differs) →
      next.Differs →
      ruledOutAtMost failed < keys.length →
      acceptProbability keys failed next
        ≤ (next.blocks : Rat) / ((keys.length : Rat) - (ruledOutAtMost failed : Rat))

/-! Non-vacuity, in GF(2) (`Irl`'s `SimpleField Bool`): the hypotheses can be met and the probability isn't
always 0. -/

/-- The seen statement [1] with tag 0; a failed try sent [0] with tag 0 (accepted only under k = 0, so k = 1 is what
survives). -/
def failedTry : Try Bool := ⟨[true], false, [false], false⟩

/-- The next try: [0] with tag 1 (accepted only under k = 1). -/
def nextTry : Try Bool := ⟨[true], false, [false], true⟩

example : PairwiseNeq [false, true] ∧ failedTry.Differs ∧ nextTry.Differs ∧
    ruledOutAtMost [failedTry] < [false, true].length := by
  refine ⟨⟨by decide, ⟨by decide, trivial⟩⟩, Or.inl (by decide), Or.inl (by decide), by decide⟩

example : survivors [false, true] [failedTry] = [true] := by decide

/-- Here the bound is met with equality: 1 ≤ 1 / (2 − 1). -/
example : ((survivors [false, true] [failedTry]).filter (fun k => accepts k nextTry)).length = 1 := by decide

end IRL.Audit.OP010
