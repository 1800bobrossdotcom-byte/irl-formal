/-
IRL-001 solved: an irreducible polynomial of degree d divides x^(2^d) + x (docs/open-problems.md#irl-001). The proof is
in the gate: Irl/Fermat.lean's `x_pow_two_pow_dvd`, from Fermat's little theorem in GF(2)[x]/g (`fermat`). Its statement
is this target's word for word: `Irreducible2` is Irl's `Irreducible`, the same definition.
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP001
open Irl

theorem solves : Target := fun g hg => x_pow_two_pow_dvd g hg

end IRL.Targets.OP001

#print axioms IRL.Targets.OP001.solves
