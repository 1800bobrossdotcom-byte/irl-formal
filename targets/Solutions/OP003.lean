/-
IRL-003 solved: every nonzero element of GF(2^128) has an inverse under the code's multiplication
(docs/open-problems.md#irl-003). The inverse is Euclid's (`Irl.pinv`), and `mulmod_gcm_inv_of_ne_zero` (Irl/BenOr.lean,
in the gate) proves it with gcmPoly's irreducibility discharged. It was first reduced to IRL-002; IRL-002 is proved.
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP003
open Irl

theorem solves : Target := fun a ha hlt =>
  ⟨pinv gcmPoly a, pinv_gcm_lt a, mulmod_gcm_inv_of_ne_zero a (Nat.pos_iff_ne_zero.mp ha) hlt⟩

end IRL.Targets.OP003

#print axioms IRL.Targets.OP003.solves
