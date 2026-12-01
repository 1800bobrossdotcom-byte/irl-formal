/-
IRL-010 solved: version 2's recycled hash key, after failed tries (docs/open-problems.md#irl-010). Each failed try
rules out only the keys it would have fitted, at most max(Lᵢ, Lᵢ') of them (mac_offset_root_bound), so at most
Σ max(Lᵢ, Lᵢ') keys are ruled out in all; the next try fits at most max(L, L') of those left. Its chance among the keys
left is then at most max(L, L') / (|keys| − Σ max(Lᵢ, Lᵢ')).
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP010
open Irl

variable {F : Type} [SimpleField F] [DecidableEq F]

/-- A list splits into what a test keeps and what it drops. -/
theorem length_filter_split {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_split p l
    cases h : p a <;> simp [h] <;> omega

/-- A union of two tests keeps at most what each keeps. -/
theorem length_filter_or {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length
  | [] => by simp
  | a :: l => by
    have ih := length_filter_or p q l
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

/-- A failed try rules out at most max(L, L') keys. -/
theorem fits_le (keys : List F) (hk : PairwiseNeq keys) (a : List F × List F × F) (ha : Differs a.1 a.2.1 a.2.2) :
    (keys.filter (macFits a.1 a.2.1 a.2.2)).length ≤ max a.1.length a.2.1.length := by
  apply mac_offset_root_bound a.1 a.2.1 a.2.2 ha _ (pairwiseNeq_filter _ keys hk)
  intro k hk'
  exact of_decide_eq_true (List.mem_filter.mp hk').2

/-- The union bound: the keys some failed try rules out are at most the sum of what each rules out. -/
theorem ruled_out_le (keys : List F) (hk : PairwiseNeq keys) :
    ∀ failed : List (List F × List F × F), (∀ a ∈ failed, Differs a.1 a.2.1 a.2.2) →
      (keys.filter (fun k => !failed.all (fun a => !macFits a.1 a.2.1 a.2.2 k))).length ≤
        (failed.map (fun a => max a.1.length a.2.1.length)).sum
  | [], _ => by simp
  | a :: failed, hd => by
    have ih := ruled_out_le keys hk failed (fun b hb => hd b (List.mem_cons_of_mem a hb))
    have ha := fits_le keys hk a (hd a List.mem_cons_self)
    -- the keys ruled out by a :: failed: those a fits, or those the rest rule out
    have hpred : (fun k => !(a :: failed).all (fun a => !macFits a.1 a.2.1 a.2.2 k)) =
        (fun k => macFits a.1 a.2.1 a.2.2 k || !failed.all (fun a => !macFits a.1 a.2.1 a.2.2 k)) := by
      funext k
      cases h : macFits a.1 a.2.1 a.2.2 k <;> simp [List.all_cons, h]
    have := length_filter_or (macFits a.1 a.2.1 a.2.2) (fun k => !failed.all (fun a => !macFits a.1 a.2.1 a.2.2 k)) keys
    rw [hpred]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- c/a ≤ c/b when 0 < b ≤ a and 0 ≤ c. -/
theorem div_le_div_of_le (c a b : Rat) (hc : 0 ≤ c) (hb : 0 < b) (hab : b ≤ a) : c / a ≤ c / b := by
  apply Classical.byContradiction
  intro hnot
  have ha : 0 < a := by grind
  have hgap : 0 < c / a - c / b := by grind
  have hprod : 0 < (c / a - c / b) * (a * b) := Rat.mul_pos hgap (Rat.mul_pos ha hb)
  have hid : (c / a - c / b) * (a * b) = c * b - c * a := by grind
  have hle : c * b ≤ c * a := Rat.mul_le_mul_of_nonneg_left hab hc
  grind

theorem solves : Target := by
  intro F _ _ keys hk failed bs bs' Δ hfailed hdiff hspent
  obtain ⟨spent, hspent_def⟩ : ∃ s, s = (failed.map (fun a => max a.1.length a.2.1.length)).sum := ⟨_, rfl⟩
  rw [← hspent_def] at hspent ⊢
  have hsplit := length_filter_split (fun k => failed.all (fun a => !macFits a.1 a.2.1 a.2.2 k)) keys
  have hout := ruled_out_le keys hk failed hfailed
  rw [← hspent_def] at hout
  have halive : keys.length - spent ≤ (alive keys failed).length := by
    unfold alive
    omega
  have hpos : (0 : Rat) < ((keys.length - spent : Nat) : Rat) := by
    have : 0 < keys.length - spent := by omega
    exact_mod_cast this
  have hnum : ((alive keys failed).filter (macFits bs bs' Δ)).length ≤ max bs.length bs'.length := by
    apply mac_offset_root_bound bs bs' Δ hdiff _ (pairwiseNeq_filter _ _ (pairwiseNeq_filter _ keys hk))
    intro k hk'
    exact of_decide_eq_true (List.mem_filter.mp hk').2
  unfold macForgeryProbability
  have hA : (0 : Rat) < ((alive keys failed).length : Rat) := by
    have : ((keys.length - spent : Nat) : Rat) ≤ ((alive keys failed).length : Rat) := by exact_mod_cast halive
    grind
  calc (((alive keys failed).filter (macFits bs bs' Δ)).length : Rat) / ((alive keys failed).length : Rat)
      ≤ ((max bs.length bs'.length : Nat) : Rat) / ((alive keys failed).length : Rat) :=
        rat_div_le_div _ _ _ hA (by exact_mod_cast hnum)
    _ ≤ ((max bs.length bs'.length : Nat) : Rat) / ((keys.length - spent : Nat) : Rat) :=
        div_le_div_of_le _ _ _ (by exact_mod_cast Nat.zero_le _) hpos (by exact_mod_cast halive)

end IRL.Targets.OP010

#print axioms IRL.Targets.OP010.solves
