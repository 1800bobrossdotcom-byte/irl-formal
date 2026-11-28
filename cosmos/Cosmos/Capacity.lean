/-
T3, capacity (COSMOS_SPEC.md §3): a finite state space can't hold more distinguishable messages than it has states.
"Distinguishable" is an injective encoding, and the statement is for every encoding: nothing is assumed about how
`enc` is computed, how fast, or by whom. Tier A, unconditional.

The shape is the Tetelestai forgery bound's (formal/lean/Irl/Mac.lean): a count over a finite set, quantified over all
functions. That is an analogy of proof shape. Neither theorem is derived from the other.
-/
import Mathlib.Data.Fintype.Card

namespace Cosmos

/-- No encoding stores more messages than there are states: at most `2 ^ S` states hold at most `2 ^ S` messages. -/
theorem capacity {Ω Msg : Type} [Fintype Ω] [Fintype Msg] (S : ℕ)
    (hΩ : Fintype.card Ω ≤ 2 ^ S) (enc : Msg → Ω) (inj : Function.Injective enc) :
    Fintype.card Msg ≤ 2 ^ S :=
  (Fintype.card_le_of_injective enc inj).trans hΩ

end Cosmos
