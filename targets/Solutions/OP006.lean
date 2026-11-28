/-
IRL-006 solved: fair dice give uniform bits (docs/open-problems.md#irl-006). Among the sequences of m rolls whose bits
(diceToBytes's stream) run to at least |s|, those that begin with s are a 1/2^|s| share, for every s.

By induction on the rolls. Of the six faces, four give two bits, one for each pair, and two give one bit, one for
each bit. So the sequences of m + 1 rolls beginning with b1 b2 t are those whose first roll is the face for b1 b2
and the rest begin with t, and those whose first roll is the face for b1 and the rest begin with b2 t:
P(m + 1, b1 b2 t) = P(m, t) + P(m, b2 t), while the ones long enough are L(m + 1, n + 2) = 4 L(m, n) + 2 L(m, n + 1).
Check: npm run targets.
-/
import Irl
import «Targets»

namespace IRL.Targets.OP006

/-- The sequences of m rolls whose bits begin with s. -/
def P (m : Nat) (s : List Bool) : Nat := ((rollsOf m).filter (fun rs => s.isPrefixOf (diceBits rs))).length
/-- The sequences of m rolls with at least k bits. -/
def L (m k : Nat) : Nat := ((rollsOf m).filter (fun rs => decide (k ≤ (diceBits rs).length))).length

theorem bits1 (rs : List Nat) : diceBits (1 :: rs) = false :: false :: diceBits rs := rfl
theorem bits2 (rs : List Nat) : diceBits (2 :: rs) = false :: true :: diceBits rs := rfl
theorem bits3 (rs : List Nat) : diceBits (3 :: rs) = true :: false :: diceBits rs := rfl
theorem bits4 (rs : List Nat) : diceBits (4 :: rs) = true :: true :: diceBits rs := rfl
theorem bits5 (rs : List Nat) : diceBits (5 :: rs) = false :: diceBits rs := rfl
theorem bits6 (rs : List Nat) : diceBits (6 :: rs) = true :: diceBits rs := rfl

/-- Counting over m + 1 rolls is counting over the first roll's six faces. -/
theorem count_succ (m : Nat) (p : List Nat → Bool) :
    ((rollsOf (m + 1)).filter p).length =
      ((rollsOf m).filter (fun rs => p (1 :: rs))).length + ((rollsOf m).filter (fun rs => p (2 :: rs))).length +
      ((rollsOf m).filter (fun rs => p (3 :: rs))).length + ((rollsOf m).filter (fun rs => p (4 :: rs))).length +
      ((rollsOf m).filter (fun rs => p (5 :: rs))).length + ((rollsOf m).filter (fun rs => p (6 :: rs))).length := by
  simp [rollsOf, List.range_succ, List.filter_append, List.filter_map, Function.comp_def]
  omega

theorem filter_false' (l : List (List Nat)) : (l.filter (fun _ => false)).length = 0 := by simp
theorem filter_true' (l : List (List Nat)) : (l.filter (fun _ => true)).length = l.length := by simp

theorem P_nil (m : Nat) : P m [] = L m 0 := by simp [P, L, List.isPrefixOf]

theorem P_zero_cons (b : Bool) (t : List Bool) : P 0 (b :: t) = 0 := by
  simp [P, rollsOf, diceBits]

theorem L_zero_succ (n : Nat) : L 0 (n + 1) = 0 := by simp [L, rollsOf, diceBits]

theorem P_succ_one (m : Nat) (b : Bool) : 2 * P (m + 1) [b] = L (m + 1) 1 := by
  unfold P L
  rw [count_succ, count_succ]
  simp only [bits1, bits2, bits3, bits4, bits5, bits6, List.isPrefixOf, List.length_cons]
  cases b <;> simp [filter_false', filter_true'] <;> omega

theorem P_succ_two (m : Nat) (b1 b2 : Bool) (t : List Bool) : P (m + 1) (b1 :: b2 :: t) = P m t + P m (b2 :: t) := by
  unfold P
  rw [count_succ]
  simp only [bits1, bits2, bits3, bits4, bits5, bits6, List.isPrefixOf]
  cases b1 <;> cases b2 <;> simp [filter_false'] <;> omega

theorem L_succ_two (m n : Nat) : L (m + 1) (n + 2) = 4 * L m n + 2 * L m (n + 1) := by
  unfold L
  rw [count_succ]
  simp [bits1, bits2, bits3, bits4, bits5, bits6]
  omega

theorem uniform : ∀ (m : Nat) (s : List Bool), 2 ^ s.length * P m s = L m s.length := by
  intro m
  induction m with
  | zero =>
    intro s
    cases s with
    | nil => simp [P_nil]
    | cons b t => simp [P_zero_cons, L_zero_succ]
  | succ m ih =>
    intro s
    match s with
    | [] => simp [P_nil]
    | [b] => simpa using P_succ_one m b
    | b1 :: b2 :: t =>
      have h1 := ih t
      have h2 := ih (b2 :: t)
      simp only [List.length_cons] at h1 h2 ⊢
      rw [P_succ_two, L_succ_two, ← h1, ← h2, Nat.pow_succ, Nat.pow_succ]
      generalize 2 ^ t.length = x
      generalize P m t = a
      generalize P m (b2 :: t) = c
      rw [Nat.mul_add, Nat.mul_right_comm (x * 2) 2 a, Nat.mul_right_comm x 2 a, Nat.mul_right_comm (x * 2) 2 c,
        Nat.mul_right_comm x 2 c]
      omega

theorem solves : Target := uniform

end IRL.Targets.OP006

#print axioms IRL.Targets.OP006.solves
