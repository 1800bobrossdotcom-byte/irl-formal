/-
IRL-004 solved: GF(2^128) as the code computes it is a `SimpleField` (docs/open-problems.md#irl-004). `Irl.GF128` is the
register's `Gf128`, the numbers below 2^128, and `Irl.gf128Field` (Irl/GF128.lean) is the instance — XOR its sum,
`mulmod gcmPoly` its product, Euclid's inverse — whose class hypothesis `GcmIrreducible` is now an instance
(`Irl.gcmIrreducible`, Irl/BenOr.lean, from IRL-002). It was first reduced to IRL-002; IRL-002 is proved.
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP004
open Irl

attribute [local irreducible] mulmod mulmodGo xtimes

/-- The instance is already built: its sum and product are the code's, by definition. -/
theorem solves : Target := ⟨gf128Field, fun _ _ => rfl, fun _ _ => rfl⟩

end IRL.Targets.OP004

#print axioms IRL.Targets.OP004.solves
