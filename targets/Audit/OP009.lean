import Irl

/-!
Audit restatement, written independently from the code: the key book's record of spent ranges never takes a byte
twice (src/tetelestai/pad.js, class KeyBook).
-/

namespace IRL.Audit.OP009

/-- The two holders: `side` is "a" or "b" (the constructor refuses anything else). -/
inductive Side where
  | a
  | b
  deriving DecidableEq, Repr

/-- One entry of `this.used`: `[start, end, side]`. -/
structure Range where
  start : Nat
  stop : Nat
  who : Side
  deriving DecidableEq, Repr

/-- What a book is built with and never changes: `bytes.length`, `side`, and whether `version === 2`. -/
structure Config where
  len : Nat
  side : Side
  v2 : Bool

/-- What changes: `this.used`, `this.failed` (failed tries by offset) and `this.failures` (by side). The same three
are what `toJSON` saves and the constructor reads back. -/
structure Book where
  used : List Range
  failed : Nat → Nat
  failures : Side → Nat

/-- `half(who)`: "a" owns `[0, middle)`, "b" owns `[middle, length)`, `middle = Math.floor(bytes.length / 2)`. -/
def half (c : Config) : Side → Nat × Nat
  | .a => (0, c.len / 2)
  | .b => (c.len / 2, c.len)

/-- `#low(who)`: where a side's spendable bytes start, `half(who)[0] + (version === 2 ? HASH_KEY_BYTES : 0)`. -/
def low (c : Config) (who : Side) : Nat := (half c who).1 + (if c.v2 then 16 else 0)

/-- `half(who)[1]`: where a side's half ends. -/
def high (c : Config) (who : Side) : Nat := (half c who).2

/-- `GRID[this.version]`: 32 bytes in version 1 (MAC_KEY_BYTES), 16 in version 2 (PAD_BYTES). -/
def grid (c : Config) : Nat := if c.v2 then 16 else 32

/-- `TRIES_PER_RANGE`. -/
def triesPerRange : Nat := 16

/-- `#next(who)`: `Math.max(#low(who), ...used.filter((r) => r[2] === who).map((r) => r[1]))`. -/
def next (c : Config) (used : List Range) (who : Side) : Nat :=
  (used.filter (fun r => decide (r.who = who))).foldl (fun m r => max m r.stop) (low c who)

/-- `#free(start, end, who)`: inside the side's spendable part, not empty, and clear of every recorded range
whatever its side (`this.used.every(([s, e]) => end <= s || start >= e)`). -/
def free (c : Config) (used : List Range) (start stop : Nat) (who : Side) : Bool :=
  decide (low c who ≤ start) && decide (stop ≤ high c who) && decide (start < stop) &&
    used.all (fun r => decide (stop ≤ r.start) || decide (r.stop ≤ start))

/-- The methods that can be called on a book. `peek` (and `hashKey`, `retired`, `left`, `toJSON`) change nothing;
`authOnce` is `take`, and `checkOnce` is `peek` then `spend` or `fail`. -/
inductive Op where
  | take (n : Nat)
  | peek (offset n : Nat) (sender : Side)
  | spend (offset n : Nat) (sender : Side)
  | fail (offset n : Nat) (sender : Side)

/-- One call. A call that throws leaves the book as it was. -/
def step (c : Config) (bk : Book) : Op → Book
  -- take(n): refuse unless n > 0 and a whole number of grid steps; refuse if n > left (left = high − next, so
  -- next + n ≤ high); start = #next(side); refuse unless #free; then used.push([start, start + n, side]).
  | .take n =>
    let start := next c bk.used c.side
    if 0 < n ∧ n % grid c = 0 ∧ start + n ≤ high c c.side ∧ free c bk.used start (start + n) c.side = true then
      { bk with used := bk.used ++ [⟨start, start + n, c.side⟩] }
    else bk
  -- peek(offset, n, from): returns bytes or null; the record is untouched.
  | .peek _ _ _ => bk
  -- spend(offset, n, from): throw unless #free, else used.push([offset, offset + n, from]).
  | .spend offset n sender =>
    if free c bk.used offset (offset + n) sender = true then
      { bk with used := bk.used ++ [⟨offset, offset + n, sender⟩] }
    else bk
  -- fail(offset, n, from): failed[offset] += 1; in version 2 failures[from] += 1; and at TRIES_PER_RANGE, if #free,
  -- used.push([offset, offset + n, from]).
  | .fail offset n sender =>
    let failed' : Nat → Nat := fun o => if o = offset then bk.failed o + 1 else bk.failed o
    let failures' : Side → Nat := fun s => if c.v2 = true ∧ s = sender then bk.failures s + 1 else bk.failures s
    let used' :=
      if triesPerRange ≤ failed' offset ∧ free c bk.used offset (offset + n) sender = true then
        bk.used ++ [⟨offset, offset + n, sender⟩]
      else bk.used
    { used := used', failed := failed', failures := failures' }

/-- Any sequence of calls, in order. -/
def run (c : Config) (bk : Book) (ops : List Op) : Book := ops.foldl (step c) bk

/-- Two ranges share a byte: some position i lies in both `[start, stop)`. -/
def Overlap (r q : Range) : Prop := ∃ i : Nat, (r.start ≤ i ∧ i < r.stop) ∧ (q.start ≤ i ∧ i < q.stop)

/-- From any saved record (any ranges at all: overlapping, empty, outside their halves), any failure counts, either
side, either version and any book length, and after any sequence of calls: the record is the saved one with ranges
added at the end, and every added range is nonempty, lies inside its side's spendable part, shares no byte with any
range that was saved, and shares no byte with any other added range. -/
def Statement : Prop :=
  ∀ (c : Config) (bk : Book) (ops : List Op),
    ∃ added : List Range,
      (run c bk ops).used = bk.used ++ added ∧
      (∀ r ∈ added, r.start < r.stop ∧ low c r.who ≤ r.start ∧ r.stop ≤ high c r.who) ∧
      (∀ r ∈ added, ∀ q ∈ bk.used, ¬ Overlap r q) ∧
      added.Pairwise (fun r q => ¬ Overlap r q)

/-! Non-vacuity: ranges do get added, by each of the three routes. -/

/-- A version 2 book of 128 bytes, side a: two `take(16)`s record [16, 32) and [32, 48). -/
example :
    (run ⟨128, .a, true⟩ ⟨[], fun _ => 0, fun _ => 0⟩ [.take 16, .take 16]).used
      = [⟨16, 32, .a⟩, ⟨32, 48, .a⟩] := by decide

/-- The same book: a statement from b at offset 80 is spent, and spending it again adds nothing. -/
example :
    (run ⟨128, .a, true⟩ ⟨[], fun _ => 0, fun _ => 0⟩ [.spend 80 16 .b, .spend 80 16 .b]).used
      = [⟨80, 96, .b⟩] := by decide

/-- Sixteen failed tries burn a range (version 1, 128 bytes, a 32-byte key at offset 64). -/
example :
    (run ⟨128, .a, false⟩ ⟨[], fun _ => 0, fun _ => 0⟩ (List.replicate 16 (.fail 64 32 .b))).used
      = [⟨64, 96, .b⟩] := by decide

/-- A saved record is respected: with [16, 32) saved for a, the next `take(16)` records [32, 48). -/
example :
    (run ⟨128, .a, true⟩ ⟨[⟨16, 32, .a⟩], fun _ => 0, fun _ => 0⟩ [.take 16]).used
      = [⟨16, 32, .a⟩, ⟨32, 48, .a⟩] := by decide

end IRL.Audit.OP009
