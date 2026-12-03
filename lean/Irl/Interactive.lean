module

/-
The interactive forger, and the union bound without independence (docs/tetelestai.md, "Many tries"; the outside
reading of 2 December, priorities 1 and 5).

`mac_side_life` takes the forger as a sequence of tries, the i-th being what it sends after i refusals, and the docs
argued in words that every adaptive forger reduces to one. Here that reduction is a theorem. The forger is a function
from the answers it has had so far (true for accepted, false for refused) to its next try; the run with key k feeds
each try's real answer back. Whatever the forger does with the answers, the event "some try in the run is accepted"
is, for every key, the event "some try on the all-refusal path fits that key": until the first success every answer is
false, so the history is false, false, …, and the try is the path's.

  interactive_eq_path        : for every key k, (some answer in the run is true) = (some path try fits k)
  mac_interactive_side_life  : any interactive forger, up to 2^16 tries of at most Lmax blocks: accepted at all with
                               probability at most 2^16·Lmax / 2^128
  mac_randomized_interactive_side_life : the same for a forger that also tosses coins: any finite mix of interactive
                               forgers, its coins independent of the key, averaged

And the union bound, in counts and in chances, for events with no independence assumed:

  union_bound_count          : |{x : some event holds}| ≤ Σ |{x : event i holds}|
  union_bound                : P(some event) ≤ Σ |{x : event i}| / |Ω|, whatever the events have to do with each other

What the model is. The forger sees accepted or refused and nothing else from the checks: no timing, no different
errors, no rolled-back state. Its own coins are fixed first: a coin-tossing forger is a mix of these, and
`mac_randomized_interactive_side_life` averages over the mix. Tags of honest statements it also sees say nothing about k (IRL-011). The cap of
2^16 failures is what pad.js counts for a side; that it is counted once across every session, device and restart is the
code's job (FAILURES_PER_SIDE, tested), not this file's.
-/
public import Irl.Tries

namespace Irl

@[expose] public section

/-- A list of answers none of which is "accepted" is all refusals. -/
theorem eq_replicate_of_not_any (l : List Bool) (h : l.any id = false) : l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq]
    exact ⟨by simpa using h.1, ih h.2⟩

variable {F : Type} [SimpleField F] [DecidableEq F]

omit [SimpleField F] [DecidableEq F] in
/-- **The union bound, in counts.** The elements where some event holds number at most the events' counts added up.
No independence: the events may have anything to do with each other. -/
theorem union_bound_count (Ω : List F) (events : List (F → Bool)) :
    (Ω.filter (fun x => events.any (fun e => e x))).length ≤ (events.map (fun e => (Ω.filter e).length)).sum := by
  induction events with
  | nil => simp
  | cons e rest ih =>
    have hor := filter_or_length_le e (fun x => rest.any (fun e => e x)) Ω
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    omega

omit [SimpleField F] [DecidableEq F] in
/-- **The union bound, in chances.** Over a uniform finite space Ω, the chance that some event holds is at most the
events' counts added up over |Ω|: the sum of their chances. No independence. -/
theorem union_bound (Ω : List F) (hn : 0 < Ω.length) (events : List (F → Bool)) :
    ((Ω.filter (fun x => events.any (fun e => e x))).length : Rat) / (Ω.length : Rat)
      ≤ (((events.map (fun e => (Ω.filter e).length)).sum : Nat) : Rat) / (Ω.length : Rat) := by
  have hc := union_bound_count Ω events
  have hcast : ((Ω.filter (fun x => events.any (fun e => e x))).length : Rat)
      ≤ (((events.map (fun e => (Ω.filter e).length)).sum : Nat) : Rat) := by exact_mod_cast hc
  have hpos : (0 : Rat) < (Ω.length : Rat) := by exact_mod_cast hn
  exact rat_div_le_div _ _ _ hpos hcast

/-- The answers an interactive forger gets with key k in its first n tries: each try is chosen from the answers before
it, and its answer is whether it fits k. -/
def answers (forger : List Bool → List F × List F × F) (k : F) : Nat → List Bool
  | 0 => []
  | n + 1 =>
    let h := answers forger k n
    h ++ [macFits (forger h).1 (forger h).2.1 (forger h).2.2 k]

theorem answers_length (forger : List Bool → List F × List F × F) (k : F) (n : Nat) :
    (answers forger k n).length = n := by
  induction n with
  | zero => simp [answers]
  | succ n ih => simp [answers, ih]

/-- The tries an interactive forger makes along the all-refusal path: the i-th is its try after i refusals. -/
def refusalPath (forger : List Bool → List F × List F × F) (Q : Nat) : List (List F × List F × F) :=
  (List.range Q).map (fun i => forger (List.replicate i false))

/-- **The reduction.** For every key k: some try in the interactive run is accepted exactly when some try on the
all-refusal path fits k. -/
theorem interactive_eq_path (forger : List Bool → List F × List F × F) (k : F) (Q : Nat) :
    (answers forger k Q).any id = anyFits (refusalPath forger Q) k := by
  induction Q with
  | zero => simp [answers, refusalPath, anyFits]
  | succ n ih =>
    have hpath : refusalPath forger (n + 1) = refusalPath forger n ++ [forger (List.replicate n false)] := by
      simp [refusalPath, List.range_succ]
    rw [hpath]
    simp only [answers, anyFits, List.any_append, List.any_cons, List.any_nil, Bool.or_false] at ih ⊢
    cases hh : (answers forger k n).any id
    · have hrep := eq_replicate_of_not_any _ hh
      rw [answers_length] at hrep
      rw [hh] at ih
      rw [← ih, hrep]
      simp
    · rw [hh] at ih
      rw [← ih]
      simp

/-- The chance, k uniform over `keys`, that an interactive forger has some try accepted within Q tries. -/
def interactiveProbability (keys : List F) (forger : List Bool → List F × List F × F) (Q : Nat) : Rat :=
  ((keys.filter (fun k => (answers forger k Q).any id)).length : Rat) / (keys.length : Rat)

theorem interactive_eq_many_tries (keys : List F) (forger : List Bool → List F × List F × F) (Q : Nat) :
    interactiveProbability keys forger Q = manyTriesProbability keys (refusalPath forger Q) := by
  unfold interactiveProbability manyTriesProbability
  have h : (fun k => (answers forger k Q).any id) = anyFits (refusalPath forger Q) := by
    funext k
    exact interactive_eq_path forger k Q
  rw [h]

/-- **A side's whole life, interactive.** Any forger that sees each try's answer and chooses the next from them, up to
Q ≤ 2^16 tries, each try on its all-refusal path a new forgery of at most Lmax blocks: accepted at all with probability
at most 2^16·Lmax / 2^128. -/
theorem mac_interactive_side_life (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (forger : List Bool → List F × List F × F) (Q Lmax : Nat) (hQ : Q ≤ 2 ^ 16)
    (hdiff : ∀ i, i < Q → ((forger (List.replicate i false)).1.length = (forger (List.replicate i false)).2.1.length
        ∧ (forger (List.replicate i false)).1 ≠ (forger (List.replicate i false)).2.1)
      ∨ coeff (forger (List.replicate i false)).2.1.reverse 0 ≠ coeff (forger (List.replicate i false)).1.reverse 0
      ∨ (forger (List.replicate i false)).2.2 ≠ 0)
    (hlen : ∀ i, i < Q → tryWeight (forger (List.replicate i false)) ≤ Lmax) :
    interactiveProbability keys forger Q ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  rw [interactive_eq_many_tries]
  exact mac_side_life keys hpw hsize (fun i => forger (List.replicate i false)) Q Lmax hQ hdiff hlen


/-- **A side's whole life, a coin-tossing interactive forger.** A forger that tosses coins and sees each answer: fix its
coins first and it is one of the deterministic interactive forgers in `coins`, the c-th with probability w_c (weights at
least 0, summing to 1), the coins independent of the key. Each, along its own all-refusal path, makes up to Q ≤ 2^16
new tries of at most Lmax blocks. Its chance of having any try accepted, the average over its coins, is at most
2^16·Lmax / 2^128. -/
theorem mac_randomized_interactive_side_life (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (coins : List (Rat × (List Bool → List F × List F × F))) (Q Lmax : Nat) (hQ : Q ≤ 2 ^ 16)
    (hw : ∀ c ∈ coins, 0 ≤ c.1) (hsum : (coins.map (fun c => c.1)).sum = 1)
    (hdiff : ∀ c ∈ coins, ∀ i, i < Q →
      ((c.2 (List.replicate i false)).1.length = (c.2 (List.replicate i false)).2.1.length
        ∧ (c.2 (List.replicate i false)).1 ≠ (c.2 (List.replicate i false)).2.1)
      ∨ coeff (c.2 (List.replicate i false)).2.1.reverse 0 ≠ coeff (c.2 (List.replicate i false)).1.reverse 0
      ∨ (c.2 (List.replicate i false)).2.2 ≠ 0)
    (hlen : ∀ c ∈ coins, ∀ i, i < Q → tryWeight (c.2 (List.replicate i false)) ≤ Lmax) :
    (coins.map (fun c => c.1 * interactiveProbability keys c.2 Q)).sum
      ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  have h := weighted_sum_le (((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat))
    (coins.map (fun c => (c.1, interactiveProbability keys c.2 Q))) (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact ⟨hw c hc, mac_interactive_side_life keys hpw hsize c.2 Q Lmax hQ (hdiff c hc) (hlen c hc)⟩)
  simp only [List.map_map, Function.comp_def] at h
  rw [hsum, Rat.one_mul] at h
  exact h

end
end Irl
