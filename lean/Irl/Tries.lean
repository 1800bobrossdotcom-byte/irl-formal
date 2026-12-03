module

/-
Many tries (docs/tetelestai.md, "Many tries"; the outside reading of 2 December asked for it).

A version 2 key book keeps each side's hash key k for its life, with a fresh pad for each statement. A forger who
holds back statements and sends forgeries gets an answer to each: accepted or refused. IRL-010 bounds the next try
after F failed ones, L/(2^128 − F·L); what the book's whole life risks was a sum of those, in words. Here it is a theorem,
by counting rather than by a chain of conditional chances:

  1. For bounding its first success, an adaptive forger in the rejection-only interface reduces to the sequence of tries
     it would make along the all-refusal path, once its own coins and any key-independent observations are fixed:
     every answer before a success is "refused". The theorems here take that path as `attacker : Nat → try`; that every
     interactive forger reduces to it is `interactive_eq_path` (Irl/Interactive.lean), proved, not argued.
  2. The keys under which some try in the sequence is accepted are the union of the keys each try fits, and each fits
     at most max(L, L') of them (`mac_offset_root_bound`). So the union has at most the sum of those.

  many_tries_count       : |{k : some try fits k}| ≤ Σ max(Lᵢ, Lᵢ')
  mac_many_tries         : with k uniform over a duplicate-free key space, the chance that any try is accepted is at
                           most Σ max(Lᵢ, Lᵢ') / |keys|
  mac_many_tries_gf128   : Q tries of at most Lmax blocks each, over GF(2^128): at most Q·Lmax / 2^128
  mac_side_life          : a forger who adapts as it likes, up to 2^16 tries (the book retires a side after 2^16
                           failures): at most 2^16·Lmax / 2^128 = Lmax / 2^112 for the side's whole life

What the model is, and isn't. A try moves a seen tag under that statement's own pad: it fits when
h_k(m') = h_k(m) + Δ, Δ the tag's change, which depends on k alone because the pad cancels. That the tags seen say nothing
about k, so k is uniform given everything the forger saw, is IRL-011 (proved). Tries off the sender's grid are refused
before any tag is checked (pad.js; docs/open-problems.md, IRL-010's second reading); tries at bytes the forger knows
nothing of succeed with chance 1/2^128 whatever k is: with the rest, in `mac_mixed_side_life` (Irl/Compose.lean). Version 1 (a fresh k and pad for each
statement, 16 failed tries a key) is the same count key by key. Across keys, the chance of any success is at most the sum
of the per-key bounds, by the union bound (`union_bound`, Irl/Interactive.lean), which needs no independence; what
needs the key book's randomness and secrecy is each per-key bound, under everything the forger saw. The attacker here is classical: it sees answers
and tags, not a quantum interface to the MAC.

This is sharper than the bound docs/tetelestai.md stated before, 2^16·L/(2^128 − 2^16·L): the unconditional chance of
any success over the side's life is at most 2^16·L/2^128.
-/
public import Irl.Galactic

namespace Irl

@[expose] public section

variable {F : Type} [SimpleField F] [DecidableEq F]

omit [SimpleField F] [DecidableEq F] in
/-- Keeping the elements that pass p or q keeps at most those that pass p plus those that pass q. -/
theorem filter_or_length_le (p q : F → Bool) (l : List F) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

/-- Whether some try in the list fits the key k. A try is (seen blocks, forged blocks, change of tag). -/
def anyFits (tries : List (List F × List F × F)) (k : F) : Bool :=
  tries.any (fun a => macFits a.1 a.2.1 a.2.2 k)

/-- The chance that some try is accepted, k drawn uniformly from `keys`. -/
def manyTriesProbability (keys : List F) (tries : List (List F × List F × F)) : Rat :=
  ((keys.filter (anyFits tries)).length : Rat) / (keys.length : Rat)

/-- What one try costs the key space: the larger of its two block counts. -/
def tryWeight (a : List F × List F × F) : Nat := max a.1.length a.2.1.length

/-- The keys under which some try fits number at most the tries' block counts added up. -/
theorem many_tries_count (keys : List F) (hpw : PairwiseNeq keys) (tries : List (List F × List F × F))
    (hdiff : ∀ a ∈ tries, (a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0) :
    (keys.filter (anyFits tries)).length ≤ (tries.map tryWeight).sum := by
  induction tries with
  | nil => simp [anyFits]
  | cons a rest ih =>
    have hone : (keys.filter (macFits a.1 a.2.1 a.2.2)).length ≤ tryWeight a := by
      have hfits : ∀ k ∈ keys.filter (macFits a.1 a.2.1 a.2.2), hornerFold k 0 a.2.1 = hornerFold k 0 a.1 + a.2.2 := by
        intro k hk
        have h := (List.mem_filter.mp hk).2
        unfold macFits at h
        exact of_decide_eq_true h
      exact mac_offset_root_bound a.1 a.2.1 a.2.2 (hdiff a (by simp)) _ (pairwiseNeq_filter _ keys hpw) hfits
    have ih' := ih (fun b hb => hdiff b (by simp [hb]))
    have hor := filter_or_length_le (macFits a.1 a.2.1 a.2.2) (anyFits rest) keys
    have heq : (fun k => anyFits (a :: rest) k) = (fun k => macFits a.1 a.2.1 a.2.2 k || anyFits rest k) := by
      funext k
      simp [anyFits, List.any_cons]
    simp only [List.map_cons, List.sum_cons]
    rw [show keys.filter (anyFits (a :: rest)) = keys.filter (fun k => macFits a.1 a.2.1 a.2.2 k || anyFits rest k) by
      rw [← heq]]
    omega

/-- **Many tries.** With k uniform over any duplicate-free key space, the chance that any of the tries is accepted is
at most the tries' block counts added up, over the number of keys. -/
theorem mac_many_tries (keys : List F) (hpw : PairwiseNeq keys) (hn : 0 < keys.length)
    (tries : List (List F × List F × F))
    (hdiff : ∀ a ∈ tries, (a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0) :
    manyTriesProbability keys tries ≤ (((tries.map tryWeight).sum : Nat) : Rat) / (keys.length : Rat) := by
  unfold manyTriesProbability
  have hcount := many_tries_count keys hpw tries hdiff
  have hcast : ((keys.filter (anyFits tries)).length : Rat) ≤ (((tries.map tryWeight).sum : Nat) : Rat) := by
    exact_mod_cast hcount
  have hpos : (0 : Rat) < (keys.length : Rat) := by exact_mod_cast hn
  exact rat_div_le_div _ _ _ hpos hcast

omit [SimpleField F] [DecidableEq F] in
/-- Block counts each at most Lmax add up to at most (number of tries)·Lmax. -/
theorem sum_weights_le (Lmax : Nat) (tries : List (List F × List F × F)) (h : ∀ a ∈ tries, tryWeight a ≤ Lmax) :
    (tries.map tryWeight).sum ≤ tries.length * Lmax := by
  induction tries with
  | nil => simp
  | cons a rest ih =>
    have ha := h a (by simp)
    have ih' := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Over GF(2^128): Q tries of at most Lmax blocks each are accepted, any of them, with chance at most Q·Lmax / 2^128. -/
theorem mac_many_tries_gf128 (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (tries : List (List F × List F × F)) (Lmax : Nat)
    (hdiff : ∀ a ∈ tries, (a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0)
    (hlen : ∀ a ∈ tries, tryWeight a ≤ Lmax) :
    manyTriesProbability keys tries ≤ ((tries.length * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  have h := mac_many_tries keys hpw (by rw [hsize]; exact Nat.two_pow_pos 128) tries hdiff
  rw [hsize] at h
  have hs := sum_weights_le Lmax tries hlen
  have hcast : (((tries.map tryWeight).sum : Nat) : Rat) ≤ ((tries.length * Lmax : Nat) : Rat) := by exact_mod_cast hs
  have hpos : (0 : Rat) < ((2 ^ 128 : Nat) : Rat) := by exact_mod_cast (Nat.two_pow_pos 128)
  exact Rat.le_trans h (rat_div_le_div _ _ _ hpos hcast)

/-- **A side's whole life.** A forger's tries along its all-refusal path: `attacker i` is the try it sends after i
refusals, whatever it computed to choose it (every interactive forger in the rejection-only interface reduces to this
path for its first success: `interactive_eq_path`, `mac_interactive_side_life`). Up to Q tries (the book retires a side after 2^16 failures, so Q ≤ 2^16), each a
new forgery of at most Lmax blocks: the chance that any is accepted is at most Q·Lmax / 2^128, so at most
2^16·Lmax / 2^128 = Lmax / 2^112 over the side's life. -/
theorem mac_side_life (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (attacker : Nat → List F × List F × F) (Q Lmax : Nat) (hQ : Q ≤ 2 ^ 16)
    (hdiff : ∀ i, i < Q → ((attacker i).1.length = (attacker i).2.1.length ∧ (attacker i).1 ≠ (attacker i).2.1)
      ∨ coeff (attacker i).2.1.reverse 0 ≠ coeff (attacker i).1.reverse 0 ∨ (attacker i).2.2 ≠ 0)
    (hlen : ∀ i, i < Q → tryWeight (attacker i) ≤ Lmax) :
    manyTriesProbability keys ((List.range Q).map attacker) ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  have hd : ∀ a ∈ (List.range Q).map attacker, (a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1)
      ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0 := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    exact hdiff i (List.mem_range.mp hi)
  have hl : ∀ a ∈ (List.range Q).map attacker, tryWeight a ≤ Lmax := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    exact hlen i (List.mem_range.mp hi)
  have h := mac_many_tries_gf128 keys hpw hsize _ Lmax hd hl
  rw [List.length_map, List.length_range] at h
  have hmul : Q * Lmax ≤ 2 ^ 16 * Lmax := Nat.mul_le_mul_right Lmax hQ
  have hcast : ((Q * Lmax : Nat) : Rat) ≤ ((2 ^ 16 * Lmax : Nat) : Rat) := by exact_mod_cast hmul
  have hpos : (0 : Rat) < ((2 ^ 128 : Nat) : Rat) := by exact_mod_cast (Nat.two_pow_pos 128)
  exact Rat.le_trans h (rat_div_le_div _ _ _ hpos hcast)

end
end Irl
