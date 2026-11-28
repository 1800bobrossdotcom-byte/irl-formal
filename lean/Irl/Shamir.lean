module

/-
Shamir's threshold secrecy (F6.4; docs/formal.md section 21; claims ledger C14), as a known result formalized.

A secret s is shared as a polynomial p of degree below k with p(0) = s, each share a point (x, p(x)) at a distinct
nonzero x. The claim that fewer than k shares say nothing about the secret is two facts about polynomials over any
field, both proved here with the machinery of Irl/Field.lean and Irl/Amd.lean:

  shamir_interpolation : through any k points at distinct x there is a polynomial of degree below k;
  shamir_uniqueness    : two polynomials of degree below k through the same k points are the same polynomial;
  shamir_secrecy       : hence, given k − 1 shares, for EVERY candidate secret s there is exactly one polynomial
                         of degree below k with p(0) = s through them.

The last is the secrecy: the k − 1 shares are consistent with every secret, by exactly one polynomial each, so
with the other coefficients drawn uniformly the shares' distribution is the same whatever the secret. What stays
outside Lean is that uniform draw (the key book's randomness, docs/tetelestai.md), and that shamir-secret-sharing's
code is this construction (that library is audited, ledger C15; it works in GF(2^8), one byte at a time, and this
file's field is any field, so GF(2^8) is covered).

Existence is Newton's construction: add the points one at a time, correcting with the nodal polynomial of the
points already added, which is 0 at each of them and not 0 at the new one. Uniqueness is the root bound of
Irl/Field.lean: the difference of two such polynomials has degree below k and k roots.
-/
public import Irl.Mac

namespace Irl

@[expose] public section

variable {F : Type} [SimpleField F]

/-! ### The nodal polynomial Π (X − x) -/

/-- Π (X − x) over the list (`mulLinear a p` is (X + a)·p): 0 exactly at the listed points. -/
def nodal : List F → List F
  | [] => [1]
  | x :: xs => mulLinear (-x) (nodal xs)

theorem nodal_length : ∀ (xs : List F), (nodal xs).length = xs.length + 1 := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show (mulLinear (-x) (nodal xs)).length = xs.length + 1 + 1
    rw [mulLinear_length, ih]

theorem nodal_eval_zero : ∀ (xs : List F) (t : F), t ∈ xs → evalPoly (nodal xs) t = 0 := by
  intro xs
  induction xs with
  | nil => intro t h; cases h
  | cons x xs ih =>
    intro t h
    show evalPoly (mulLinear (-x) (nodal xs)) t = 0
    rw [mulLinear_eval]
    rcases List.mem_cons.mp h with rfl | hmem
    · rw [SimpleField.add_neg, sf_zero_mul]
    · rw [ih t hmem, sf_mul_zero]

theorem nodal_eval_ne_zero : ∀ (xs : List F) (t : F), (∀ x ∈ xs, t ≠ x) → evalPoly (nodal xs) t ≠ 0 := by
  intro xs
  induction xs with
  | nil =>
    intro t _ h
    have h1 : evalPoly (nodal []) t = 1 := by
      show 1 + t * 0 = 1
      rw [sf_mul_zero, sf_add_zero]
    rw [h1] at h
    exact SimpleField.zero_ne_one h.symm
  | cons x xs ih =>
    intro t hall h
    rw [show nodal (x :: xs) = mulLinear (-x) (nodal xs) from rfl, mulLinear_eval] at h
    rcases sf_integral _ _ h with h1 | h2
    · have hsub : t - x = 0 := by rw [SimpleField.sub_eq]; exact h1
      exact hall x (List.mem_cons_self ..) (sf_sub_eq_zero t x hsub)
    · exact ih t (fun y hy => hall y (List.mem_cons_of_mem x hy)) h2

/-! ### Existence: Newton's construction -/

/-- The correction step's algebra: p + (y − p)·n⁻¹·n = y when n ≠ 0. -/
theorem newton_step (p y n : F) (hn : n ≠ 0) : p + (y + -p) * SimpleField.inv n * n = y := by
  rw [SimpleField.mul_assoc, SimpleField.mul_comm (SimpleField.inv n) n, SimpleField.mul_inv_cancel n hn, sf_mul_one,
      SimpleField.add_comm y, ← SimpleField.add_assoc, SimpleField.add_neg, SimpleField.zero_add]

/-- Add each remaining point in turn to a polynomial through the points `done`, correcting with the nodal
polynomial of `done`'s x's: it is 0 at all of them and not 0 at the new x. -/
def newton (done : List (F × F)) (p : List F) : List (F × F) → List F
  | [] => p
  | q :: rest =>
    newton (q :: done)
      (polyAdd p (polyScale ((q.2 + -(evalPoly p q.1)) * SimpleField.inv (evalPoly (nodal (done.map Prod.fst)) q.1)) (nodal (done.map Prod.fst))))
      rest

theorem newton_spec :
    ∀ (rest done : List (F × F)) (p : List F),
      p.length ≤ done.length →
      (∀ d ∈ done, evalPoly p d.1 = d.2) →
      PairwiseNeq (rest.map Prod.fst) →
      (∀ q ∈ rest, ∀ d ∈ done, q.1 ≠ d.1) →
      (newton done p rest).length ≤ done.length + rest.length ∧
      (∀ d ∈ done, evalPoly (newton done p rest) d.1 = d.2) ∧
      (∀ q ∈ rest, evalPoly (newton done p rest) q.1 = q.2) := by
  intro rest
  induction rest with
  | nil =>
    intro done p hlen hdone _ _
    show p.length ≤ done.length + ([] : List (F × F)).length ∧ (∀ d ∈ done, evalPoly p d.1 = d.2) ∧
      (∀ q ∈ ([] : List (F × F)), evalPoly p q.1 = q.2)
    refine ⟨by simpa using hlen, hdone, ?_⟩
    intro q hq
    cases hq
  | cons q rest ih =>
    intro done p hlen hdone hpw hdis
    have hNzero : ∀ d ∈ done, evalPoly (nodal (done.map Prod.fst)) d.1 = 0 :=
      fun d hd => nodal_eval_zero _ _ (List.mem_map_of_mem hd)
    have hNq : evalPoly (nodal (done.map Prod.fst)) q.1 ≠ 0 := by
      apply nodal_eval_ne_zero
      intro x hx
      obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hx
      rw [← hdx]
      exact hdis q (List.mem_cons_self ..) d hd
    have hdef : newton done p (q :: rest)
        = newton (q :: done)
            (polyAdd p (polyScale ((q.2 + -(evalPoly p q.1)) * SimpleField.inv (evalPoly (nodal (done.map Prod.fst)) q.1)) (nodal (done.map Prod.fst))))
            rest := rfl
    rw [hdef]
    have hlen' : (polyAdd p (polyScale ((q.2 + -(evalPoly p q.1)) * SimpleField.inv (evalPoly (nodal (done.map Prod.fst)) q.1)) (nodal (done.map Prod.fst)))).length
        ≤ (q :: done).length := by
      rw [polyAdd_length, polyScale_length, nodal_length, List.length_map, List.length_cons]
      omega
    have hdone' : ∀ d ∈ q :: done,
        evalPoly (polyAdd p (polyScale ((q.2 + -(evalPoly p q.1)) * SimpleField.inv (evalPoly (nodal (done.map Prod.fst)) q.1)) (nodal (done.map Prod.fst)))) d.1 = d.2 := by
      intro d hd
      rw [polyAdd_eval, polyScale_eval]
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact newton_step _ _ _ hNq
      · rw [hdone d hd', hNzero d hd', sf_mul_zero, sf_add_zero]
    have hpw' : PairwiseNeq (rest.map Prod.fst) := hpw.2
    have hdis' : ∀ q' ∈ rest, ∀ d ∈ q :: done, q'.1 ≠ d.1 := by
      intro q' hq' d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact fun h => hpw.1 q'.1 (List.mem_map_of_mem hq') h.symm
      · exact hdis q' (List.mem_cons_of_mem q hq') d hd'
    obtain ⟨hl, hd, hr⟩ := ih (q :: done) _ hlen' hdone' hpw' hdis'
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_cons] at hl
      rw [List.length_cons]
      omega
    · intro d hd0
      exact hd d (List.mem_cons_of_mem q hd0)
    · intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq''
      · exact hd q' (List.mem_cons_self ..)
      · exact hr q' hq''

/-- **Interpolation.** Through any points at distinct x there is a polynomial of degree below their number. -/
theorem shamir_interpolation (pts : List (F × F)) (hpw : PairwiseNeq (pts.map Prod.fst)) :
    ∃ p : List F, p.length ≤ pts.length ∧ ∀ q ∈ pts, evalPoly p q.1 = q.2 := by
  obtain ⟨hl, -, hfit⟩ := newton_spec pts [] [] (Nat.le_refl 0) (by intro d hd; cases hd) hpw (by intro q _ d hd; cases hd)
  exact ⟨newton [] [] pts, by simpa using hl, hfit⟩

/-! ### Uniqueness: the root bound -/

/-- A polynomial with no nonzero coefficient has every coefficient 0. -/
theorem coeff_zero_of_not_nonzero : ∀ (p : List F), ¬ PolyNonzero p → ∀ i, coeff p i = 0 := by
  intro p
  induction p with
  | nil => intro _ i; exact coeff_oob [] i (Nat.zero_le i)
  | cons c cs ih =>
    intro h i
    have hc : c = 0 := Classical.byContradiction (fun hne => h (Or.inl hne))
    have hcs : ¬ PolyNonzero cs := fun hcs => h (Or.inr hcs)
    cases i with
    | zero => exact hc
    | succ i => exact ih hcs i

/-- **Uniqueness.** Two polynomials of degree below k through the same k points at distinct x have the same
coefficients. -/
theorem shamir_uniqueness (k : Nat) (pts : List (F × F)) (hpw : PairwiseNeq (pts.map Prod.fst)) (hk : pts.length = k)
    (p q : List F) (hp : p.length ≤ k) (hq : q.length ≤ k)
    (hpfit : ∀ r ∈ pts, evalPoly p r.1 = r.2) (hqfit : ∀ r ∈ pts, evalPoly q r.1 = r.2) :
    ∀ i, coeff p i = coeff q i := by
  have hlen : (polySub p q).length ≤ k := by
    show (polyAdd p (polyNeg q)).length ≤ k
    rw [polyAdd_length, polyNeg_length]
    omega
  have hzero : ∀ i, coeff (polySub p q) i = 0 := by
    apply coeff_zero_of_not_nonzero
    intro hnz
    have hroots : ∀ x ∈ pts.map Prod.fst, evalPoly (polySub p q) x = 0 := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      rw [polySub_eval, hpfit r hr, hqfit r hr, SimpleField.add_neg]
    cases k with
    | zero =>
      have hnil : polySub p q = [] := by
        cases h : polySub p q with
        | nil => rfl
        | cons c cs => rw [h] at hlen; simp at hlen
      rw [hnil] at hnz
      exact hnz
    | succ k =>
      have hcount := poly_root_bound k (polySub p q) (pts.map Prod.fst) (by omega) hnz hpw hroots
      rw [List.length_map, hk] at hcount
      omega
  intro i
  have h := hzero i
  rw [polySub_coeff] at h
  exact sf_eq_of_add_neg _ _ h

/-! ### The secrecy -/

/-- **Threshold secrecy.** Given k − 1 shares at distinct nonzero x, for every candidate secret s there is a
polynomial of degree below k with p(0) = s through all of them, and any other such polynomial has the same
coefficients: exactly one per candidate secret, whichever the secret is. -/
theorem shamir_secrecy (k : Nat) (shares : List (F × F)) (hk : shares.length + 1 = k)
    (hpw : PairwiseNeq (shares.map Prod.fst)) (hnz : ∀ r ∈ shares, r.1 ≠ 0) (s : F) :
    ∃ p : List F, p.length ≤ k ∧ evalPoly p 0 = s ∧ (∀ r ∈ shares, evalPoly p r.1 = r.2) ∧
      ∀ p' : List F, p'.length ≤ k → evalPoly p' 0 = s → (∀ r ∈ shares, evalPoly p' r.1 = r.2) →
        ∀ i, coeff p' i = coeff p i := by
  have hpw' : PairwiseNeq (((0, s) :: shares).map Prod.fst) := by
    show (∀ b ∈ shares.map Prod.fst, (0 : F) ≠ b) ∧ PairwiseNeq (shares.map Prod.fst)
    refine ⟨?_, hpw⟩
    intro b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    exact fun h => hnz r hr h.symm
  obtain ⟨hl, -, hfit⟩ := newton_spec ((0, s) :: shares) [] [] (Nat.le_refl 0) (by intro d hd; cases hd) hpw' (by intro q _ d hd; cases hd)
  have hlen : (newton [] [] ((0, s) :: shares)).length ≤ k := by
    simp only [List.length_nil, List.length_cons, Nat.zero_add] at hl
    omega
  refine ⟨newton [] [] ((0, s) :: shares), hlen, hfit (0, s) (List.mem_cons_self ..), ?_, ?_⟩
  · intro r hr
    exact hfit r (List.mem_cons_of_mem _ hr)
  · intro p' hp' hp0 hpfit
    apply shamir_uniqueness k ((0, s) :: shares) hpw' (by simp [hk]) p' (newton [] [] ((0, s) :: shares)) hp' hlen
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hp0
      · exact hpfit r hr'
    · exact hfit

end
end Irl
