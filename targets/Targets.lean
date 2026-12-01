/-
IRL's open problems as Lean statements (docs/open-problems.md). Each is `def Target : Prop` in its own namespace,
named by its permanent ID (formal/targets/ids.json): a statement, not a proof, so nothing here needs `sorry` and
nothing here is a claim. Type-checked against the Irl library, outside the gate (scripts/lean.mjs), by
npm run targets, which also checks each solution in Solutions/.

A solution is a theorem `solves : Target`, kernel-checked with the standard axioms only; it joins the gate, and its
ledger row (docs/claims.md) moves, in the same commit. The format follows Alex Townsend's OpenProblemsInNLA
(permanent numbers, a precise statement, ratings and a status for each); the statements are ours.
-/
import Irl

namespace IRL.Targets
open Irl

/-- g is irreducible over GF(2) (bit i the coefficient of x^i): not a unit, and every factorization is trivial. -/
def Irreducible2 (g : Nat) : Prop := 1 < g ∧ ∀ a b : Nat, pmul a b = g → a = 1 ∨ b = 1

/-- The numbers below 2^128: GF(2^128)'s elements as gcm.js holds them. -/
def Gf128 : Type := { a : Nat // a < 2 ^ 128 }

namespace OP001
/-- Rabin's lemma, the half the irreducibility test needs: an irreducible g of degree d divides x^(2^d) + x. -/
def Target : Prop :=
  ∀ g : Nat, Irreducible2 g → prem ((1 <<< (2 ^ Nat.log2 g)) ^^^ 2) g = 0
end OP001

namespace OP002
/-- GCM's polynomial x^128 + x^7 + x^2 + x + 1 is irreducible over GF(2). -/
def Target : Prop := Irreducible2 gcmPoly
end OP002

namespace OP003
/-- Every nonzero element has an inverse under the code's multiplication (Gcm.lean's mulmod). -/
def Target : Prop :=
  ∀ a : Nat, 0 < a → a < 2 ^ 128 → ∃ b : Nat, b < 2 ^ 128 ∧ mulmod gcmPoly a b = 1
end OP003

namespace OP004
/-- GF(2^128) as the code computes it is a SimpleField: XOR its sum, mulmod its product. Then every generic theorem
(hornerFold, amdTag, the forgery and tamper bounds) is about the code's own field. -/
def Target : Prop :=
  ∃ inst : SimpleField Gf128,
    (∀ a b : Gf128, (inst.toAdd.add a b).val = a.val ^^^ b.val) ∧
    (∀ a b : Gf128, (inst.toMul.mul a b).val = mulmod gcmPoly a.val b.val)
end OP004

namespace OP005
/-- mixSources (src/tetelestai/entropy.js): XOR with one uniform source is uniform, whatever the other is. The other
source's outcomes are any list (a distribution, by multiplicity), independent of x: each z < 2^n comes up
ys.length times in the 2^n · ys.length pairs, so with chance 1/2^n. -/
def Target : Prop :=
  ∀ (n : Nat) (ys : List Nat) (z : Nat), (∀ y ∈ ys, y < 2 ^ n) → z < 2 ^ n →
    ((List.range (2 ^ n)).flatMap (fun x => ys.map (fun y => x ^^^ y))).count z = ys.length
end OP005

namespace OP006
/-- diceToBytes's bit stream (src/tetelestai/entropy.js): a roll of 1–4 gives the two bits of its value less one,
high first; a 5 or 6 gives one bit, its value less five. -/
def diceBits : List Nat → List Bool
  | [] => []
  | r :: rs =>
    (if r ≤ 4 then [decide ((r - 1) / 2 = 1), decide ((r - 1) % 2 = 1)] else [decide (r - 5 = 1)]) ++ diceBits rs

/-- Every sequence of m rolls of a die, faces 1 to 6. -/
def rollsOf : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (List.range 6).flatMap (fun f => (rollsOf m).map (fun rs => (f + 1) :: rs))

/-- Fair dice give uniform bits: among the sequences of m rolls that give at least |s| bits, the ones whose bits
begin with s are exactly a 1/2^|s| share, for every s. -/
def Target : Prop :=
  ∀ (m : Nat) (s : List Bool),
    2 ^ s.length * ((rollsOf m).filter (fun rs => s.isPrefixOf (diceBits rs))).length =
      ((rollsOf m).filter (fun rs => decide (s.length ≤ (diceBits rs).length))).length
end OP006

namespace OP007
/-- shamir-secret-sharing's field: x^8 + x^4 + x^3 + x + 1 (0x11b) is irreducible, and every nonzero byte has an
inverse modulo it. That the library's log and exp tables compute this product is checked for all 65,536 pairs in
tests/open-problems.test.js; this is the half that makes it a field. -/
def Target : Prop :=
  Irreducible2 0x11b ∧ ∀ a : Nat, 0 < a → a < 256 → ∃ b : Nat, b < 256 ∧ pmulmod 0x11b a b = 1
end OP007

namespace OP008
/-! Ollivier–Ricci curvature as src/server/curvature.js computes it, on a graph with vertices `Fin n` and weights
`w a b` (an edge where positive, of length 1 / w a b). -/

/-- Symmetric, no loops, no negative weights. -/
def Weighted (n : Nat) (w : Fin n → Fin n → Rat) : Prop :=
  (∀ a b, w a b = w b a) ∧ (∀ a, w a a = 0) ∧ (∀ a b, 0 ≤ w a b)

def sumFin (n : Nat) (f : Fin n → Rat) : Rat := ((List.finRange n).map f).sum

def minOpt : Option Rat → Option Rat → Option Rat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- One round of shortest paths: reach b through one more edge c–b where that is shorter. -/
def relax (n : Nat) (w : Fin n → Fin n → Rat) (d : Fin n → Fin n → Option Rat) (a b : Fin n) : Option Rat :=
  (List.finRange n).foldl
    (fun acc c => minOpt acc (if 0 < w c b then (d a c).map (· + 1 / w c b) else none)) (d a b)

/-- The path metric, as curvature.js's `distances` measures it (Dijkstra there, Bellman–Ford here: the same lengths
when weights are positive): n rounds, enough for every shortest path; none if unreachable. -/
def dist (n : Nat) (w : Fin n → Fin n → Rat) : Fin n → Fin n → Option Rat :=
  Nat.repeat (relax n w) n (fun a b => if a = b then some 0 else none)

def degree (n : Nat) (w : Fin n → Fin n → Rat) (x : Fin n) : Nat :=
  ((List.finRange n).filter (fun z => decide (0 < w x z))).length

def total (n : Nat) (w : Fin n → Fin n → Rat) (x : Fin n) : Rat := sumFin n (w x)

/-- The walk from x (curvature.js `walk`): to each neighbour with chance weight / total weight, no laziness. -/
def walk (n : Nat) (w : Fin n → Fin n → Rat) (x z : Fin n) : Rat := w x z / total n w x

def edgeCount (n : Nat) (w : Fin n → Fin n → Rat) : Nat :=
  ((List.finRange n).flatMap (fun a => (List.finRange n).filter (fun b => decide (a < b ∧ 0 < w a b)))).length

/-- A tree: connected, with one edge fewer than vertices. -/
def IsTree (n : Nat) (w : Fin n → Fin n → Rat) : Prop :=
  Weighted n w ∧ (∀ a b, (dist n w a b).isSome) ∧ edgeCount n w + 1 = n

/-- A transport plan from the walk at x to the walk at y. -/
def IsPlan (n : Nat) (w : Fin n → Fin n → Rat) (x y : Fin n) (π : Fin n → Fin n → Rat) : Prop :=
  (∀ a b, 0 ≤ π a b) ∧ (∀ a, sumFin n (π a) = walk n w x a) ∧ (∀ b, sumFin n (fun a => π a b) = walk n w y b)

def cost (n : Nat) (w : Fin n → Fin n → Rat) (π : Fin n → Fin n → Rat) : Rat :=
  sumFin n (fun a => sumFin n (fun b => π a b * (dist n w a b).getD 0))

/-- The closed form of W₁ on a tree's edge x–y of weight w: (d_x − 1)/W_x + (d_y − 1)/W_y + |1 − w/W_x − w/W_y| / w,
with d the degrees and W the total weights at each end. κ(x, y) = 1 − w · W₁. -/
def closedW1 (n : Nat) (w : Fin n → Fin n → Rat) (x y : Fin n) : Rat :=
  let s := 1 - w x y / total n w x - w x y / total n w y
  ((degree n w x : Rat) - 1) / total n w x + ((degree n w y : Rat) - 1) / total n w y + max s (-s) / w x y

/-- On every edge of every finite weighted tree, the cheapest transport plan costs exactly the closed form. -/
def Target : Prop :=
  ∀ (n : Nat) (w : Fin n → Fin n → Rat), IsTree n w → ∀ x y : Fin n, 0 < w x y →
    (∀ π, IsPlan n w x y π → closedW1 n w x y ≤ cost n w π) ∧
    (∃ π, IsPlan n w x y π ∧ cost n w π = closedW1 n w x y)
end OP008

namespace OP009
/-! src/tetelestai/pad.js's KeyBook, as far as which bytes are spent: a book of `len` bytes, version 1 or 2, and the
record of spent ranges, each [start, stop) with the side whose half it is in. -/

inductive Side
  | a
  | b
  deriving DecidableEq

structure Range where
  start : Nat
  stop : Nat
  who : Side

/-- A side's half: a owns [0, len/2), b owns [len/2, len) (pad.js `half`). -/
def half (len : Nat) : Side → Nat × Nat
  | .a => (0, len / 2)
  | .b => (len / 2, len)

/-- Where a side's spendable bytes start: its half, after the 16-byte hash key in version 2 (pad.js `#low`). -/
def low (len version : Nat) (who : Side) : Nat := (half len who).1 + (if version = 2 then 16 else 0)

/-- pad.js `#free`: a nonempty range inside who's spendable part that touches no range spent, whoever spent it. -/
def free (len version : Nat) (used : List Range) (start stop : Nat) (who : Side) : Bool :=
  decide (low len version who ≤ start) && decide (stop ≤ (half len who).2) && decide (start < stop) &&
    used.all (fun r => decide (stop ≤ r.start) || decide (r.stop ≤ start))

/-- One change to the record. pad.js adds a range in three places, `take` (this side's next bytes), `spend` (the
other side's range, once its tag checked) and `fail` (a range burned at its last allowed failed try), and each adds it
only when `free` allows; anything else leaves the record as it was. -/
inductive Step (len version : Nat) : List Range → List Range → Prop
  | add (used : List Range) (start stop : Nat) (who : Side) :
      free len version used start stop who = true → Step len version used (used ++ [⟨start, stop, who⟩])
  | same (used : List Range) : Step len version used used

/-- Any number of changes. -/
inductive Steps (len version : Nat) : List Range → List Range → Prop
  | refl (used : List Range) : Steps len version used used
  | tail (u v w : List Range) : Steps len version u v → Step len version v w → Steps len version u w

/-- Two ranges share no byte. -/
def Apart (r q : Range) : Prop := r.stop ≤ q.start ∨ q.stop ≤ r.start

/-- Not empty, and inside its side's spendable part. -/
def Inside (len version : Nat) (r : Range) : Prop :=
  low len version r.who ≤ r.start ∧ r.start < r.stop ∧ r.stop ≤ (half len r.who).2

/-- From any saved record (even one a bug or a tamperer wrote), whatever happens next, the ranges added are inside
their owner's spendable part, so a phone never takes from the other side's half and version 2's hash keys are never
spent as pads; they share no byte with any range already recorded, nor with each other. No byte is spent twice. -/
def Target : Prop :=
  ∀ (len version : Nat) (u₀ u : List Range), Steps len version u₀ u →
    ∃ added : List Range, u = u₀ ++ added ∧
      (∀ r ∈ added, Inside len version r) ∧
      (∀ r ∈ added, ∀ q ∈ u₀, Apart r q) ∧
      added.Pairwise Apart
end OP009

namespace OP010
/-- A try that isn't the statement itself with its own tag: mac_forgery_probability's hypothesis. -/
def Differs {F : Type} [SimpleField F] (bs bs' : List F) (Δ : F) : Prop :=
  (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ Δ ≠ 0

/-- The keys no failed try has ruled out: each try is (the blocks of the statement it changed, its own blocks, how far
it moved the tag), and it rules out the keys it would have fitted. -/
def alive {F : Type} [SimpleField F] [DecidableEq F] (keys : List F) (failed : List (List F × List F × F)) : List F :=
  keys.filter (fun k => failed.all (fun a => !macFits a.1 a.2.1 a.2.2 k))

/-- Version 2 of the key book keeps a side's hash key k for the book's life, with a fresh pad for each statement
(src/tetelestai/pad.js). The tags seen say nothing about k (IRL-011); a failed try does: it rules out the keys it would
have fitted. So after failed tries with blocks of lengths Lᵢ and Lᵢ', the next try, with the key uniform among those
still alive, succeeds with chance at most max(L, L') / (|keys| − Σ max(Lᵢ, Lᵢ')). -/
def Target : Prop :=
  ∀ (F : Type) [SimpleField F] [DecidableEq F] (keys : List F), PairwiseNeq keys →
    ∀ (failed : List (List F × List F × F)) (bs bs' : List F) (Δ : F),
      (∀ a ∈ failed, Differs a.1 a.2.1 a.2.2) → Differs bs bs' Δ →
      (failed.map (fun a => max a.1.length a.2.1.length)).sum < keys.length →
      macForgeryProbability (alive keys failed) bs bs' Δ ≤
        ((max bs.length bs'.length : Nat) : Rat) /
          ((keys.length - (failed.map (fun a => max a.1.length a.2.1.length)).sum : Nat) : Rat)
end OP010

namespace OP011
/-- Every list of q pads drawn from `pads`, each pad drawn on its own. -/
def padVectors {F : Type} (pads : List F) : Nat → List (List F)
  | 0 => [[]]
  | q + 1 => pads.flatMap (fun r => (padVectors pads q).map (fun rs => r :: rs))

/-- The tags of a side's statements in version 2: each statement's blocks hashed with the one key k, plus its own pad
(mac.js's tagOf with the book's hash key and the statement's pad). -/
def tagsOf {F : Type} [SimpleField F] (k : F) : List (List F) → List F → List F
  | bs :: stmts, r :: rs => (hornerFold k 0 bs + r) :: tagsOf k stmts rs
  | _, _ => []

/-- With pads used once, the tags of any number of statements say nothing about the hash key: for every key, exactly
one list of pads gives the tags seen, so with the pads uniform every key is as likely after the tags as before. -/
def Target : Prop :=
  ∀ (F : Type) [SimpleField F] [DecidableEq F] (pads : List F), PairwiseNeq pads → (∀ x : F, x ∈ pads) →
    ∀ (stmts : List (List F)) (tags : List F), tags.length = stmts.length → ∀ k : F,
      ((padVectors pads stmts.length).filter (fun rs => decide (tagsOf k stmts rs = tags))).length = 1
end OP011

namespace OP012
/-- What recovery puts back for one value of x (shares.js recoverReport): the message of the first group of k shares,
in order, whose put-back encoding passes the AMD check; none if no group does. Each group is the offset its shares
make, fixed before x is drawn: s' the message, a the shift of x, c the shift of the tag. A group with no changed share
in it is (s, 0, 0). -/
def firstPassing {F : Type} [SimpleField F] [DecidableEq F] (s : List F) (groups : List (List F × F × F)) (x : F) :
    Option (List F) :=
  (groups.find? (fun g => amdPasses s g.1 g.2.1 g.2.2 x)).map (fun g => g.1)

/-- Detecting, not voting: when some group of k shares has none changed, trying the groups in turn puts back the true
message for every x but at most (number of groups) · (d + 1). So f changed shares (fewer than k, so the offsets can't
depend on x) are survived with n − f ≥ k shares, where correcting them would need n − 2f ≥ k. -/
def Target : Prop :=
  ∀ (F : Type) [SimpleField F] [DecidableEq F], (∀ b : F, b + b = 0) →
    ∀ (d : Nat), d % 2 = 1 → ∀ (s : List F), s.length = d →
    ∀ (groups : List (List F × F × F)), (∀ g ∈ groups, g.1.length = d) → (s, 0, 0) ∈ groups →
    ∀ (xs : List F), PairwiseNeq xs →
      (xs.filter (fun x => decide (firstPassing s groups x ≠ some s))).length ≤ groups.length * (d + 1)
end OP012

namespace OP013
/-! A key book open on one phone in any number of tabs (docs/tetelestai.md#what-it-doesnt-cover): the record saved on
the phone, the record each tab loaded and changed since, the range a tab took for a statement and hasn't sent, and every
range sent. Ranges, `free`, `Apart` and `Inside` are IRL-009's. The two rules are the phone's: one tab changes the book
at a time, as John Nash's network for a machine of many control units lets "only one" message reach a unit "at a time"
(RAND RM-1361, 1954); and the record is saved before a statement leaves. -/
open OP009

/-- What one tab holds: the record as it loaded and changed it (none when the book isn't open there), a range it took
for a statement and hasn't sent, and whether its record is the one saved (just loaded, or saved since it last changed). -/
structure Tab where
  mem : Option (List Range)
  pending : Option Range
  saved : Bool

/-- A tab with the book closed. -/
def closed : Tab := ⟨none, none, false⟩

/-- Tab i replaced by t. -/
def put (tabs : Nat → Tab) (i : Nat) (t : Tab) : Nat → Tab := fun j => if j = i then t else tabs j

/-- The phone: the saved record, which tab holds the book's lock, its tabs, and the ranges sent, in order. -/
structure World where
  disk : List Range
  lock : Option Nat
  tabs : Nat → Tab
  sent : List Range

/-- Which rules the phone keeps: one tab at a time (the lock), and the record saved before a statement leaves. -/
structure Rules where
  oneWriter : Bool
  saveFirst : Bool

/-- Tab i may change the book: it has the record m open, and holds the lock when the rules have one. -/
def Holds (rules : Rules) (w : World) (i : Nat) (m : List Range) : Prop :=
  (w.tabs i).mem = some m ∧ (rules.oneWriter = true → w.lock = some i)

/-- One thing happening on the phone, for the book's `side`. A tab opens the book (loads the saved record; with the
lock, only when no tab holds it). It takes its side's next range for a statement (pad.js `take`, under `free` of its own
record), or records a range of the other phone's (`spend`, `fail`). It saves its record, which replaces the saved one.
It sends the statement it took (with save-first, only once its record is saved). It closes, or dies, and the lock is
let go. Or the phone stops, and every tab's memory is lost; the saved record stays. -/
inductive Move (rules : Rules) (len version : Nat) (side : Side) : World → World → Prop
  | openTab (w : World) (i : Nat) :
      (w.tabs i).mem = none → (rules.oneWriter = true → w.lock = none) →
      Move rules len version side w { w with lock := some i, tabs := put w.tabs i ⟨some w.disk, none, true⟩ }
  | take (w : World) (i : Nat) (m : List Range) (start stop : Nat) :
      Holds rules w i m → (w.tabs i).pending = none → free len version m start stop side = true →
      Move rules len version side w
        { w with tabs := put w.tabs i ⟨some (m ++ [⟨start, stop, side⟩]), some ⟨start, stop, side⟩, false⟩ }
  | note (w : World) (i : Nat) (m : List Range) (start stop : Nat) (who : Side) :
      Holds rules w i m → free len version m start stop who = true →
      Move rules len version side w
        { w with tabs := put w.tabs i { w.tabs i with mem := some (m ++ [⟨start, stop, who⟩]), saved := false } }
  | save (w : World) (i : Nat) (m : List Range) :
      Holds rules w i m →
      Move rules len version side w { w with disk := m, tabs := put w.tabs i { w.tabs i with saved := true } }
  | send (w : World) (i : Nat) (r : Range) :
      (w.tabs i).pending = some r → (rules.saveFirst = true → (w.tabs i).saved = true) →
      Move rules len version side w { w with sent := w.sent ++ [r], tabs := put w.tabs i { w.tabs i with pending := none } }
  | closeTab (w : World) (i : Nat) :
      Move rules len version side w
        { w with lock := if w.lock = some i then none else w.lock, tabs := put w.tabs i closed }
  | stop (w : World) :
      Move rules len version side w { w with lock := none, tabs := fun _ => closed }

/-- Any number of things happening. -/
inductive Runs (rules : Rules) (len version : Nat) (side : Side) : World → World → Prop
  | refl (w : World) : Runs rules len version side w w
  | tail (u v w : World) : Runs rules len version side u v → Move rules len version side v w →
      Runs rules len version side u w

/-- The phone as it starts: the record saved (any record), no tab open, nothing sent yet. -/
def start (d₀ : List Range) : World := ⟨d₀, none, fun _ => closed, []⟩

/-- With one tab at a time and the record saved before a statement leaves: from any saved record, however the tabs
interleave, close, die or the phone stops, the ranges sent share no byte with each other or with the saved record, and
each is inside this phone's own spendable part. No byte goes out twice. -/
def Target : Prop :=
  ∀ (len version : Nat) (side : Side) (d₀ : List Range) (w : World),
    Runs ⟨true, true⟩ len version side (start d₀) w →
      w.sent.Pairwise Apart ∧ ∀ r ∈ w.sent, Inside len version r ∧ r.who = side ∧ ∀ q ∈ d₀, Apart r q
end OP013

namespace OP014
/-! src/server/trust-graph.js `flowTrust`, the part that moves trust (docs/formal.md, TB1): `n` accounts, a
friendship's weight `w i j` (0 for none; a friendship whose two people met irl weighs more), the trust each account
starts with `t₀` (the seeds' shares), and a group `S` (a bot farm, or any group at all). Each step, an account hands
all its trust to its friends in proportion to the friendships' weights, or keeps it when it has none; what an account
ends with is the last two steps averaged. -/

/-- A sum over the n accounts. -/
def total (n : Nat) (f : Fin n → Rat) : Rat := ((List.finRange n).map f).sum

/-- What an account's trust is shared out over: its friendships' weights added up (trust-graph.js `weighed`). -/
def weighed (n : Nat) (w : Fin n → Fin n → Rat) (i : Fin n) : Rat := total n (w i)

/-- What account i hands account j in one step, out of trust t: its trust times the friendship's part of its
weights, or, when it has no friendship, all of it to itself. -/
def flow (n : Nat) (w : Fin n → Fin n → Rat) (t : Fin n → Rat) (i j : Fin n) : Rat :=
  if weighed n w i = 0 then (if i = j then t i else 0) else t i * w i j / weighed n w i

/-- One step: each account gets what every account hands it. -/
def step (n : Nat) (w : Fin n → Fin n → Rat) (t : Fin n → Rat) : Fin n → Rat :=
  fun j => total n (fun i => flow n w t i j)

/-- The trust after k steps. -/
def after (n : Nat) (w : Fin n → Fin n → Rat) (t₀ : Fin n → Rat) : Nat → Fin n → Rat
  | 0 => t₀
  | k + 1 => step n w (after n w t₀ k)

/-- What an account ends with after `steps` steps: the last two averaged, so that on a graph with two sides where the
swing stops doesn't decide who has it (with no steps, what it started with). -/
def final (n : Nat) (w : Fin n → Fin n → Rat) (t₀ : Fin n → Rat) (steps : Nat) (j : Fin n) : Rat :=
  (after n w t₀ steps j + after n w t₀ (steps - 1) j) / 2

/-- What S holds of trust t. -/
def held (n : Nat) (S : Fin n → Bool) (t : Fin n → Rat) : Rat := total n (fun j => if S j then t j else 0)

/-- What crossed into S in step k: everything an account outside S handed to one in it. -/
def crossedAt (n : Nat) (w : Fin n → Fin n → Rat) (t₀ : Fin n → Rat) (S : Fin n → Bool) (k : Nat) : Rat :=
  total n (fun i => if S i then 0 else total n (fun j => if S j then flow n w (after n w t₀ k) i j else 0))

/-- trust-graph.js `crossed`: what S started with (0 for a group holding no seed), plus everything that crossed into
it over the steps. -/
def crossed (n : Nat) (w : Fin n → Fin n → Rat) (t₀ : Fin n → Rat) (S : Fin n → Bool) (steps : Nat) : Rat :=
  held n S t₀ + ((List.range steps).map (crossedAt n w t₀ S)).sum

/-- Trust is conserved, TB1: for friendships of any weights at least 0, any start at least 0, any group S and any
number of steps, what S ends with is at most what crossed into it, however S is wired inside; and for any line L above
0, at most crossed / L of S's accounts end with L or more. A score is the lower of an account's share and its mass
(trust-graph.js), so an account over the line has a mass of at least the line: at most crossed ÷ line of a farm's
accounts count, whatever its shape. -/
def Target : Prop :=
  ∀ (n : Nat) (w : Fin n → Fin n → Rat) (t₀ : Fin n → Rat) (S : Fin n → Bool) (steps : Nat),
    (∀ i j, 0 ≤ w i j) → (∀ j, 0 ≤ t₀ j) →
      held n S (final n w t₀ steps) ≤ crossed n w t₀ S steps ∧
      ∀ L : Rat, 0 < L →
        (((List.finRange n).filter (fun j => S j && decide (L ≤ final n w t₀ steps j))).length : Rat) * L ≤
          crossed n w t₀ S steps
end OP014

end IRL.Targets
