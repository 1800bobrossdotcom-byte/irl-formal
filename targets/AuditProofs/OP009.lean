/-
The audit of IRL-009 (formal/targets/Audit/OP009.lean, written by a reader who hadn't seen the register's statement)
follows from the register's solution. The audit models the whole book (take, peek, spend and fail, with the grid and
the failure counters); each of its operations is one of the register's steps (a range added under `free`) or none, and
its ranges are the register's renamed.
-/
import Irl
import «Targets»
import Solutions.OP009
import Audit.OP009

namespace IRL.AuditProofs.OP009

open IRL.Audit.OP009 in
/-- The audit's sides are the register's. -/
def toS : Side → IRL.Targets.OP009.Side
  | .a => .a
  | .b => .b

open IRL.Audit.OP009 in
def ofS : IRL.Targets.OP009.Side → Side
  | .a => .a
  | .b => .b

open IRL.Audit.OP009 in
def toR (r : Range) : IRL.Targets.OP009.Range := ⟨r.start, r.stop, toS r.who⟩

open IRL.Audit.OP009 in
def ofR (r : IRL.Targets.OP009.Range) : Range := ⟨r.start, r.stop, ofS r.who⟩

theorem ofR_toR (r : IRL.Audit.OP009.Range) : ofR (toR r) = r := by
  cases r with | mk s e w => cases w <;> rfl

theorem toR_ofR (r : IRL.Targets.OP009.Range) : toR (ofR r) = r := by
  cases r with | mk s e w => cases w <;> rfl

/-- A book's version as the register counts it. -/
def ver (c : IRL.Audit.OP009.Config) : Nat := if c.v2 then 2 else 1

theorem half_eq (c : IRL.Audit.OP009.Config) (w : IRL.Audit.OP009.Side) :
    IRL.Targets.OP009.half c.len (toS w) = IRL.Audit.OP009.half c w := by
  cases w <;> rfl

theorem low_eq (c : IRL.Audit.OP009.Config) (w : IRL.Audit.OP009.Side) :
    IRL.Targets.OP009.low c.len (ver c) (toS w) = IRL.Audit.OP009.low c w := by
  unfold IRL.Targets.OP009.low IRL.Audit.OP009.low ver
  rw [half_eq]
  cases c.v2 <;> simp

theorem free_eq (c : IRL.Audit.OP009.Config) (used : List IRL.Audit.OP009.Range) (s e : Nat)
    (w : IRL.Audit.OP009.Side) :
    IRL.Targets.OP009.free c.len (ver c) (used.map toR) s e (toS w) = IRL.Audit.OP009.free c used s e w := by
  unfold IRL.Targets.OP009.free IRL.Audit.OP009.free IRL.Audit.OP009.high
  rw [low_eq, half_eq, List.all_map]
  rfl

/-- Each of the audit's operations is one of the register's steps. -/
theorem step_is (c : IRL.Audit.OP009.Config) (bk : IRL.Audit.OP009.Book) (op : IRL.Audit.OP009.Op) :
    IRL.Targets.OP009.Step c.len (ver c) (bk.used.map toR) ((IRL.Audit.OP009.step c bk op).used.map toR) := by
  have add : ∀ s e w, IRL.Audit.OP009.free c bk.used s e w = true →
      IRL.Targets.OP009.Step c.len (ver c) (bk.used.map toR)
        ((bk.used ++ [(⟨s, e, w⟩ : IRL.Audit.OP009.Range)]).map toR) := by
    intro s e w h
    rw [List.map_append, List.map_singleton]
    exact IRL.Targets.OP009.Step.add _ s e (toS w) (by rw [free_eq]; exact h)
  cases op with
  | take n =>
    simp only [IRL.Audit.OP009.step]
    split
    · rename_i h; exact add _ _ _ h.2.2.2
    · exact IRL.Targets.OP009.Step.same _
  | peek o n s => exact IRL.Targets.OP009.Step.same _
  | spend o n s =>
    simp only [IRL.Audit.OP009.step]
    split
    · rename_i h; exact add _ _ _ h
    · exact IRL.Targets.OP009.Step.same _
  | fail o n s =>
    have ite_step : ∀ (P : Prop) [Decidable P], (P → IRL.Audit.OP009.free c bk.used o (o + n) s = true) →
        IRL.Targets.OP009.Step c.len (ver c) (bk.used.map toR)
          ((if P then bk.used ++ [(⟨o, o + n, s⟩ : IRL.Audit.OP009.Range)] else bk.used).map toR) := by
      intro P _ hP
      by_cases h : P
      · simp only [h, ↓reduceIte]; exact add _ _ _ (hP h)
      · simp only [h, ↓reduceIte]; exact IRL.Targets.OP009.Step.same _
    exact ite_step _ (fun h => h.2)

theorem run_is (c : IRL.Audit.OP009.Config) :
    ∀ (ops : List IRL.Audit.OP009.Op) (bk : IRL.Audit.OP009.Book),
      IRL.Targets.OP009.Steps c.len (ver c) (bk.used.map toR) ((IRL.Audit.OP009.run c bk ops).used.map toR) := by
  intro ops
  induction ops with
  | nil => intro bk; exact IRL.Targets.OP009.Steps.refl _
  | cons op ops ih =>
    intro bk
    have h1 := step_is c bk op
    have h2 := ih (IRL.Audit.OP009.step c bk op)
    simp only [IRL.Audit.OP009.run, List.foldl_cons] at h2 ⊢
    -- prepend one step to a run of steps
    have prepend : ∀ u v w, IRL.Targets.OP009.Step c.len (ver c) u v →
        IRL.Targets.OP009.Steps c.len (ver c) v w → IRL.Targets.OP009.Steps c.len (ver c) u w := by
      intro u v w huv hvw
      induction hvw with
      | refl => exact IRL.Targets.OP009.Steps.tail _ _ _ (IRL.Targets.OP009.Steps.refl _) huv
      | tail v' w' _ hstep ih' => exact IRL.Targets.OP009.Steps.tail _ _ _ ih' hstep
    exact prepend _ _ _ h1 h2

theorem holds : IRL.Audit.OP009.Statement := by
  intro c bk ops
  obtain ⟨added, heq, hin, hapart, hpw⟩ :=
    IRL.Targets.OP009.solves c.len (ver c) _ _ (run_is c ops bk)
  have hback : ∀ l : List IRL.Audit.OP009.Range, (l.map toR).map ofR = l := by
    intro l; rw [List.map_map]; conv => rhs; rw [← List.map_id l]
    exact List.map_congr_left (fun r _ => ofR_toR r)
  refine ⟨added.map ofR, ?_, ?_, ?_, ?_⟩
  · have := congrArg (List.map ofR) heq
    rw [hback, List.map_append, hback] at this
    exact this
  · intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2, h3⟩ := hin r' hr'
    have hlow := low_eq c (ofR r').who
    have hhalf := half_eq c (ofR r').who
    rw [show toS (ofR r').who = r'.who by cases r' with | mk s e w => cases w <;> rfl] at hlow hhalf
    simp only [IRL.Audit.OP009.high, ofR] at hlow hhalf ⊢
    refine ⟨h2, by rw [← hlow]; exact h1, by rw [← hhalf]; exact h3⟩
  · intro r hr q hq
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have := hapart r' hr' (toR q) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rintro ⟨i, ⟨a1, a2⟩, ⟨b1, b2⟩⟩
    simp only [IRL.Targets.OP009.Apart, toR, ofR] at this a1 a2
    omega
  · rw [List.pairwise_map]
    refine hpw.imp ?_
    intro r q h
    rintro ⟨i, ⟨a1, a2⟩, ⟨b1, b2⟩⟩
    simp only [IRL.Targets.OP009.Apart, ofR] at h a1 a2 b1 b2
    omega

end IRL.AuditProofs.OP009

#print axioms IRL.AuditProofs.OP009.holds
