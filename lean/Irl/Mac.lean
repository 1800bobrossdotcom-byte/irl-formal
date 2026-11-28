module

/-
The forgery bound of Tetelestai's one-time MAC (src/tetelestai/mac.js, docs/tetelestai.md#one-time-authentication,
docs/formal.md section 17), in Lean with no Mathlib. The tag of a message with blocks b_1 .. b_L (the last the
length block) under the one-time key (k, r) is

  tag = r + b_1·k^L + b_2·k^(L−1) + … + b_L·k        computed as mac.js computes it: h = (h + b)·k per block.

What F6.3 relies on: shown one (message, tag), a forger who names another message and a tag is right only when
H(blocks') − H(blocks) equals the tag offset they chose — the pad r cancels in the difference — and that equation
in k is a nonzero polynomial of degree at most max(L, L'), so at most max(L, L') of the 2^128 keys satisfy it.
This file proves that root count:

  hornerFold_eq_macHash : mac.js's loop computes k · (the blocks' reversal, read as a polynomial at k);
  mac_offset_root_bound : every list of distinct keys k with H(blocks') = H(blocks) + Δ has length at most
                          max(L, L'), unless blocks' = blocks and Δ = 0.

The "unless" needs one fact about the encoding, carried as the hypothesis: the two block lists differ at the same
length, or their LAST blocks differ, or Δ ≠ 0. mac.js guarantees the first two for any two different messages:
same byte length means same block count with a differing block, and different byte lengths mean differing length
blocks — the length block is why two messages never share a block sequence. Dividing by 2^128 is bookkeeping
(k uniform, used once: the key book).

SPDX-License-Identifier: Apache-2.0 (Irl/Field.lean adapts Alexander S. Donahue's secmesh-pqsi; this file is IRL's).
-/
public import Irl.Amd

namespace Irl

@[expose] public section

variable {F : Type} [SimpleField F]

/-- mac.js's loop: for each block, h = (h + b) · k. The tag is this plus the pad r. -/
def hornerFold (k : F) : F → List F → F
  | acc, [] => acc
  | acc, b :: rest => hornerFold k ((acc + b) * k) rest

/-- The hash as a polynomial: k times the reversed blocks read as coefficients, lowest first. -/
def macHash (bs : List F) (k : F) : F := k * evalPoly bs.reverse k

theorem hornerFold_spec (k : F) : ∀ (bs : List F) (acc : F),
    hornerFold k acc bs = acc * powF k bs.length + k * evalPoly bs.reverse k := by
  intro bs
  induction bs with
  | nil =>
    intro acc
    show acc = acc * powF k 0 + k * evalPoly ([] : List F).reverse k
    rw [show powF k 0 = (1 : F) from rfl, sf_mul_one,
        show (([] : List F).reverse) = ([] : List F) from rfl,
        show evalPoly ([] : List F) k = 0 from rfl, sf_mul_zero, sf_add_zero]
  | cons b rest ih =>
    intro acc
    show hornerFold k ((acc + b) * k) rest
       = acc * powF k (rest.length + 1) + k * evalPoly (b :: rest).reverse k
    rw [ih ((acc + b) * k)]
    have hrev : (b :: rest).reverse = rest.reverse ++ [b] := by simp
    rw [hrev, evalPoly_append]
    have hb : evalPoly ([b] : List F) k = b := by
      show b + k * evalPoly ([] : List F) k = b
      rw [show evalPoly ([] : List F) k = 0 from rfl, sf_mul_zero, sf_add_zero]
    rw [hb, List.length_reverse]
    -- ((acc + b)·k)·kⁿ + k·E  =  acc·(k·kⁿ) + (k·E + b·(k·kⁿ))
    have h1 : (acc + b) * k * powF k rest.length
            = acc * (k * powF k rest.length) + b * (k * powF k rest.length) := by
      rw [SimpleField.mul_assoc, sf_right_distrib]
    have h2 : k * (evalPoly rest.reverse k + powF k rest.length * b)
            = k * evalPoly rest.reverse k + b * (k * powF k rest.length) := by
      rw [SimpleField.left_distrib, ← SimpleField.mul_assoc k (powF k rest.length) b,
          SimpleField.mul_comm (k * powF k rest.length) b]
    rw [h1, h2, show powF k (rest.length + 1) = k * powF k rest.length from rfl,
        SimpleField.add_assoc,
        SimpleField.add_comm (b * (k * powF k rest.length)) (k * evalPoly rest.reverse k)]

/-- mac.js's loop is the polynomial: hornerFold from 0 is k · evalPoly of the reversed blocks. -/
theorem hornerFold_eq_macHash (k : F) (bs : List F) : hornerFold k 0 bs = macHash bs k := by
  rw [hornerFold_spec k bs 0, sf_zero_mul, SimpleField.zero_add, macHash]

/-- The last block (mac.js's length block) is the reversal's constant coefficient. -/
theorem coeff_reverse_zero_last (l : List F) (b : F) : coeff (l ++ [b]).reverse 0 = b := by
  have h : (l ++ [b]).reverse = b :: l.reverse := by simp
  rw [h]
  rfl

theorem polyAdd_length : ∀ (p q : List F), (polyAdd p q).length = max p.length q.length := by
  intro p
  induction p with
  | nil => intro q; show q.length = max 0 q.length; omega
  | cons a p ih =>
    intro q
    cases q with
    | nil => show (a :: p).length = max (a :: p).length 0; omega
    | cons b q =>
      show (polyAdd p q).length + 1 = max (p.length + 1) (q.length + 1)
      rw [ih q]
      omega

/--
**The MAC offset theorem.** Any forgery offset — other blocks, a tag moved by Δ — that isn't (same blocks, Δ = 0)
is consistent with at most max(L, L') keys. This is F6.3's root count: with k uniform over GF(2^128) and used once,
a forger shown one (message, tag) is right about another message with probability at most max(L, L')/2^128.
The hypothesis is what mac.js's encoding guarantees for two different messages: the block lists differ at equal
length, or their last blocks (the length blocks) differ, or the forger moved the tag over the same message.
-/
theorem mac_offset_root_bound
    (bs bs' : List F) (Δ : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ Δ ≠ 0)
    (ks : List F) (hpw : PairwiseNeq ks)
    (hpass : ∀ k ∈ ks, hornerFold k 0 bs' = hornerFold k 0 bs + Δ) :
    ks.length ≤ max bs.length bs'.length := by
  -- The difference, as one polynomial in k: k·E' − (Δ + k·E).
  let D : List F := polySub (0 :: bs'.reverse) (addConst Δ (0 :: bs.reverse))
  have hDlen : D.length = max bs.length bs'.length + 1 := by
    show (polySub (0 :: bs'.reverse) (addConst Δ (0 :: bs.reverse))).length
       = max bs.length bs'.length + 1
    rw [polySub, polyAdd_length, polyNeg_length]
    show max (0 :: bs'.reverse).length ((Δ + 0) :: bs.reverse).length = max bs.length bs'.length + 1
    simp only [List.length_cons, List.length_reverse]
    omega
  have hDcoeff0 : coeff D 0 = 0 + -(Δ + 0) := by
    show coeff (polySub (0 :: bs'.reverse) (addConst Δ (0 :: bs.reverse))) 0 = 0 + -(Δ + 0)
    rw [polySub_coeff]
    rfl
  have hDcoeffS : ∀ i, coeff D (i + 1) = coeff bs'.reverse i + -(coeff bs.reverse i) := by
    intro i
    show coeff (polySub (0 :: bs'.reverse) (addConst Δ (0 :: bs.reverse))) (i + 1)
       = coeff bs'.reverse i + -(coeff bs.reverse i)
    rw [polySub_coeff]
    rfl
  -- Every key the forgery fits is a root.
  have hroots : ∀ k ∈ ks, evalPoly D k = 0 := by
    intro k hk
    have hp := hpass k hk
    rw [hornerFold_eq_macHash, hornerFold_eq_macHash] at hp
    show evalPoly (polySub (0 :: bs'.reverse) (addConst Δ (0 :: bs.reverse))) k = 0
    rw [polySub_eval, addConst_eval]
    have he : evalPoly (0 :: bs'.reverse) k = macHash bs' k := by
      show 0 + k * evalPoly bs'.reverse k = k * evalPoly bs'.reverse k
      rw [SimpleField.zero_add]
    have he' : evalPoly (0 :: bs.reverse) k = macHash bs k := by
      show 0 + k * evalPoly bs.reverse k = k * evalPoly bs.reverse k
      rw [SimpleField.zero_add]
    rw [he, he', hp, SimpleField.add_comm (macHash bs k) Δ, SimpleField.add_neg]
  -- The polynomial isn't zero: a coefficient is nonzero, whichever part of the offset is.
  have hnz : PolyNonzero D := by
    rcases hdiff with ⟨hlen, hne⟩ | hlast | hΔ
    · -- Same length, different blocks: the reversals differ somewhere.
      have hrevne : bs'.reverse ≠ bs.reverse := by
        intro h
        apply hne
        have := congrArg List.reverse h
        simpa using this.symm
      have hwit : ∃ i, coeff bs'.reverse i ≠ coeff bs.reverse i := by
        apply Classical.byContradiction
        intro hall
        apply hrevne
        apply coeff_ext bs'.reverse bs.reverse (by simp [hlen])
        intro i
        apply Classical.byContradiction
        intro hne'
        exact hall ⟨i, hne'⟩
      obtain ⟨i, hi⟩ := hwit
      apply polyNonzero_of_coeff D (i + 1)
      rw [hDcoeffS i]
      intro h0
      exact hi (sf_eq_of_add_neg _ _ h0)
    · -- The last blocks (the length blocks) differ.
      apply polyNonzero_of_coeff D 1
      rw [hDcoeffS 0]
      intro h0
      exact hlast (sf_eq_of_add_neg _ _ h0)
    · -- Same message, tag moved: the constant coefficient is −Δ.
      apply polyNonzero_of_coeff D 0
      rw [hDcoeff0, SimpleField.zero_add, sf_add_zero]
      intro h0
      apply hΔ
      have h1 : Δ + -Δ = 0 := SimpleField.add_neg Δ
      rw [h0, sf_add_zero] at h1
      exact h1
  exact poly_root_bound (max bs.length bs'.length) D ks (by omega) hnz hpw hroots

/-- d = blocks [b₁, b₂] over GF(2): the loop and the polynomial agree. -/
example (k : Bool) : hornerFold k 0 [true, false] = macHash [true, false] k := hornerFold_eq_macHash k _

end
end Irl
