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

end IRL.Targets
