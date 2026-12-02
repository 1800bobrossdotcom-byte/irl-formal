module

/-
The Knightian cloak (docs/tetelestai.md, "Risk, Knightian uncertainty and counts").

Frank Knight (1921) split the unknown in two: risk, which has a probability, and uncertainty, which has none. Tetelestai
puts probability only where it controls it, and meets everything else with "for all":

  risk                  : the key book's randomness. At least one source is uniform (a fair die, a coin): that is the
                          only probability any bound here uses.
  Knightian uncertainty : the other sources (a phone's generator, a second die nobody checked, an adversary's choice),
                          the forger's strategy and its computing (Irl/Galactic.lean, Irl/Tries.lean), which model of
                          set theory holds (the bounds are counts of finite sets). None of these gets a distribution;
                          each is quantified over.

The cloak is the mixing step (IRL-005, proved over bytes in formal/targets/Solutions/OP005.lean): add one uniform source
to anything independent of it and the sum is uniform, whatever the anything is. In GF(2^128) addition is XOR, so here it
is over the field: the key k = u + w, u uniform over the 2^128 keys, w whatever the other sources add up to, fixed before
u is drawn and with no distribution at all. The sums u + w run over the same 2^128 keys, each once, so every bound
proved for a uniform key holds for k, for every w.

  pairwiseNeq_map_add   : adding a fixed w keeps the keys distinct
  knightian_cloak_mac   : one forgery, any w: at most max(L, L') / 2^128
  knightian_side_life   : a side's whole life, any w, any forger adapting as it likes: at most 2^16·Lmax / 2^128

What the cloak doesn't cover: w must not depend on u (a source that sees the die before it speaks is not independent),
and at least one source must really be uniform. That is the key book's randomness (docs/tetelestai.md, "Where the
randomness comes from"), not mathematics: the one assumption left, and it is about our own dice, not about anyone else.
-/
public import Irl.Tries

namespace Irl

@[expose] public section

variable {F : Type} [SimpleField F] [DecidableEq F]

omit [DecidableEq F] in
/-- a + w = b + w gives a = b. -/
theorem sf_add_right_cancel (a b w : F) (h : a + w = b + w) : a = b := by
  rw [SimpleField.add_comm a w, SimpleField.add_comm b w] at h
  exact sf_add_left_cancel w a b h

omit [DecidableEq F] in
/-- Adding a fixed w to every key keeps the keys distinct. -/
theorem pairwiseNeq_map_add (w : F) (keys : List F) (h : PairwiseNeq keys) :
    PairwiseNeq (keys.map (fun u => u + w)) := by
  induction keys with
  | nil => simp [PairwiseNeq]
  | cons a rest ih =>
    simp only [List.map_cons, PairwiseNeq] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro b hb heq
    rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
    exact h.1 c hc (sf_add_right_cancel a c w heq)

/-- **The cloak, one forgery.** The key is u + w: u uniform over the 2^128 keys, w anything independent of it (the
other sources, an adversary's choice), with no distribution assumed. A forgery that is new passes with probability at
most max(L, L') / 2^128, for every w. -/
theorem knightian_cloak_mac (keys pads : List F) (hk : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (w : F)
    (bs bs' : List F) (t t' : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ t' ≠ t) :
    macPadConditional (keys.map (fun u => u + w)) pads bs t bs' t'
      ≤ ((max bs.length bs'.length : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  exact mac_pad_security_gf128 (keys.map (fun u => u + w)) pads (pairwiseNeq_map_add w keys hk)
    (by rw [List.length_map, hsize]) hp hall bs bs' t t' hdiff

/-- **The cloak, a side's whole life.** The key is u + w as above, w with no distribution; the forger adapts as it
likes (`attacker i` its try after i refusals), up to 2^16 tries of at most Lmax blocks: any of them is accepted with
probability at most 2^16·Lmax / 2^128, for every w. -/
theorem knightian_side_life (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128) (w : F)
    (attacker : Nat → List F × List F × F) (Q Lmax : Nat) (hQ : Q ≤ 2 ^ 16)
    (hdiff : ∀ i, i < Q → ((attacker i).1.length = (attacker i).2.1.length ∧ (attacker i).1 ≠ (attacker i).2.1)
      ∨ coeff (attacker i).2.1.reverse 0 ≠ coeff (attacker i).1.reverse 0 ∨ (attacker i).2.2 ≠ 0)
    (hlen : ∀ i, i < Q → tryWeight (attacker i) ≤ Lmax) :
    manyTriesProbability (keys.map (fun u => u + w)) ((List.range Q).map attacker)
      ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  exact mac_side_life (keys.map (fun u => u + w)) (pairwiseNeq_map_add w keys hpw) (by rw [List.length_map, hsize])
    attacker Q Lmax hQ hdiff hlen

end
end Irl
