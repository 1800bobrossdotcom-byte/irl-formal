/-
The audit of IRL-010 (formal/targets/Audit/OP010.lean, written by a reader who hadn't seen the register's statement)
follows from the register's solution. The audit's try names a seen statement and tag and a forged one; it is accepted
under k exactly when the register's `macFits` holds for the two block lists and the tag's shift (forged − seen), and its
other parts (differs, the keys left, the bound) are the register's, written another way.
-/
import Irl
import «Targets»
import Solutions.OP010
import Audit.OP010

namespace IRL.AuditProofs.OP010
open Irl

theorem add_neg_cancel_right {F : Type} [SimpleField F] (x y : F) : x + y + -y = x := by
  rw [SimpleField.add_assoc, SimpleField.add_neg, sf_add_zero]

theorem neg_add_cancel_right {F : Type} [SimpleField F] (x y : F) : x + -y + y = x := by
  rw [SimpleField.add_assoc, SimpleField.add_comm (-y) y, SimpleField.add_neg, sf_add_zero]

theorem add_sub_iff {F : Type} [SimpleField F] (a b c d : F) : a + (b - c) = d ↔ a = c + (d - b) := by
  simp only [SimpleField.sub_eq]
  constructor
  · intro h
    rw [← h, SimpleField.add_comm b (-c), ← SimpleField.add_assoc a (-c) b, add_neg_cancel_right,
      SimpleField.add_comm c (a + -c), neg_add_cancel_right]
  · intro h
    rw [h, SimpleField.add_comm c (d + -b), SimpleField.add_assoc (d + -b) c (b + -c), SimpleField.add_comm b (-c),
      ← SimpleField.add_assoc c (-c) b, SimpleField.add_neg, SimpleField.zero_add, neg_add_cancel_right]

/-- The register's view of a try: its two block lists and how far it moves the tag. -/
def toT {F : Type} [SimpleField F] (τ : IRL.Audit.OP010.Try F) : List F × List F × F :=
  (τ.seen, τ.forged, τ.forgedTag - τ.seenTag)

theorem accepts_eq {F : Type} [SimpleField F] [DecidableEq F] (k : F) (τ : IRL.Audit.OP010.Try F) :
    IRL.Audit.OP010.accepts k τ = macFits (toT τ).1 (toT τ).2.1 (toT τ).2.2 k := by
  unfold IRL.Audit.OP010.accepts macFits IRL.Audit.OP010.tagOf IRL.Audit.OP010.padUnder toT
  simp only [add_sub_iff]

theorem coeff_rev {F : Type} [SimpleField F] : ∀ bs : List F, coeff bs.reverse 0 = bs.getLastD 0
  | [] => rfl
  | [x] => rfl
  | x :: y :: ys => by
    have ih := coeff_rev (y :: ys)
    rw [List.reverse_cons, coeff_append_lt _ _ 0 (by simp)]
    rw [ih]; rfl

theorem differs_of {F : Type} [SimpleField F] (τ : IRL.Audit.OP010.Try F) (h : τ.Differs) :
    IRL.Targets.OP010.Differs (toT τ).1 (toT τ).2.1 (toT τ).2.2 := by
  unfold IRL.Targets.OP010.Differs toT
  simp only [coeff_rev]
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (fun e => h e.symm))
  · exact Or.inr (Or.inr (fun e => h (sf_sub_eq_zero _ _ e)))

theorem foldl_add : ∀ (l : List Nat) (acc : Nat), l.foldl (· + ·) acc = acc + l.sum
  | [], acc => by simp
  | x :: l, acc => by simp only [List.foldl_cons, List.sum_cons, foldl_add l (acc + x)]; omega

theorem holds : IRL.Audit.OP010.Statement := by
  intro F _ _ keys hpw failed next hfailed hnext hsum
  let failed' := failed.map toT
  have hS : IRL.Audit.OP010.ruledOutAtMost failed = (failed'.map (fun a => max a.1.length a.2.1.length)).sum := by
    unfold IRL.Audit.OP010.ruledOutAtMost
    rw [foldl_add, List.map_map]
    simp only [Nat.zero_add]
    rfl
  have hsurv : IRL.Audit.OP010.survivors keys failed = IRL.Targets.OP010.alive keys failed' := by
    unfold IRL.Audit.OP010.survivors IRL.Targets.OP010.alive
    simp only [failed', List.all_map, Function.comp_def, accepts_eq]
  have hd : ∀ a ∈ failed', IRL.Targets.OP010.Differs a.1 a.2.1 a.2.2 := by
    intro a ha
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ha
    exact differs_of τ (hfailed τ hτ)
  have key := IRL.Targets.OP010.solves F keys hpw failed' (toT next).1 (toT next).2.1 (toT next).2.2 hd
    (differs_of next hnext) (by rw [← hS]; exact hsum)
  have hP : IRL.Audit.OP010.acceptProbability keys failed next =
      macForgeryProbability (IRL.Targets.OP010.alive keys failed') (toT next).1 (toT next).2.1 (toT next).2.2 := by
    unfold IRL.Audit.OP010.acceptProbability macForgeryProbability
    rw [hsurv]
    simp only [accepts_eq]
  rw [hP]
  have hle : IRL.Audit.OP010.ruledOutAtMost failed ≤ keys.length := Nat.le_of_lt hsum
  have hc : ((keys.length - IRL.Audit.OP010.ruledOutAtMost failed : Nat) : Rat) =
      (keys.length : Rat) - (IRL.Audit.OP010.ruledOutAtMost failed : Rat) := by
    have h2 : (keys.length : Rat) = ((IRL.Audit.OP010.ruledOutAtMost failed + (keys.length -
        IRL.Audit.OP010.ruledOutAtMost failed) : Nat) : Rat) := by congr 1; omega
    rw [h2, Rat.natCast_add]; grind
  rw [← hS, hc] at key
  exact key

end IRL.AuditProofs.OP010

#print axioms IRL.AuditProofs.OP010.holds
