/-
IRL-002 solved: GCM's polynomial x^128 + x^7 + x^2 + x + 1 is irreducible (docs/open-problems.md#irl-002). The proof is
in the gate: Irl/BenOr.lean's `gcm_poly_irreducible`, by Ben-Or's test — gcd(gcmPoly, x^(2^d) + x) = 1 for d = 1 to 64,
computed by the kernel with the code's squaring loop — and IRL-001.
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP002
open Irl

theorem solves : Target := gcm_poly_irreducible

end IRL.Targets.OP002

#print axioms IRL.Targets.OP002.solves
