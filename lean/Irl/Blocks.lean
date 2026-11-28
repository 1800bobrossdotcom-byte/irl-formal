module

/-
Two different messages never share a block sequence (docs/formal.md section 22; claims ledger C19).

mac.js's blocksOf: the message's 16-byte blocks read big-endian as field elements, the last zero-padded, then one block
holding the length in bytes. The forgery bound (Irl/Mac.lean, mac_offset_root_bound) needs the two block lists to
differ — the same length with a differing block, or differing last blocks — and until now that the splitting
guarantees it was tested, not proved. Here it is a theorem about the splitting itself, over the bytes: `blocksOf` is
injective on messages shorter than 2^128 bytes (the length block is the length mod 2^128, so beyond that it would
wrap; no message is that long), and the shape the bound asks for follows (`blocks_differ`).

Blocks are natural numbers here, a 16-byte block read big-endian as field.js's fromBytes reads it, not field elements:
the join to the generic theorems over F is GF(2^128) as a `SimpleField`, which is not built (section 20). The vectors
(Irl/Vectors.lean) pin this `blocksOf` to mac.js's by bytes: the kernel splits each message and recomputes its tag.
-/

namespace Irl

@[expose] public section

/-- Bytes to a number, big-endian: field.js's fromBytes. -/
def beNat (bytes : List Nat) : Nat := bytes.foldl (fun acc b => acc * 256 + b) 0

/-- A block's bytes, zero-padded at the end to 16 (mac.js: block.set(message.subarray(i, i + 16))). -/
def padBlock (l : List Nat) : List Nat := l ++ List.replicate (16 - l.length) 0

/-- The 16-byte blocks of a message; the fuel bounds the recursion, and the message's length is enough of it. -/
def blocks16Go : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: rest => beNat (padBlock ((b :: rest).take 16)) :: blocks16Go fuel ((b :: rest).drop 16)

def blocks16 (msg : List Nat) : List Nat := blocks16Go msg.length msg

/-- mac.js's blocksOf: the blocks, then the length block. -/
def blocksOf (msg : List Nat) : List Nat := blocks16 msg ++ [msg.length % 2 ^ 128]

/-! ### Big-endian reading is injective on bytes -/

theorem beNat_go : ∀ (l : List Nat) (acc : Nat),
    l.foldl (fun acc b => acc * 256 + b) acc = acc * 256 ^ l.length + beNat l := by
  intro l
  induction l with
  | nil => intro acc; simp [beNat]
  | cons b l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    have hb : beNat (b :: l) = b * 256 ^ l.length + beNat l := by
      show l.foldl (fun acc b => acc * 256 + b) (0 * 256 + b) = _
      rw [ih]
      simp
    rw [hb, List.length_cons, Nat.pow_succ]
    grind

theorem beNat_cons (b : Nat) (l : List Nat) : beNat (b :: l) = b * 256 ^ l.length + beNat l := by
  show l.foldl (fun acc b => acc * 256 + b) (0 * 256 + b) = _
  rw [beNat_go]
  simp

theorem beNat_lt : ∀ (l : List Nat), (∀ b ∈ l, b < 256) → beNat l < 256 ^ l.length := by
  intro l
  induction l with
  | nil => intro _; show 0 < 1; decide
  | cons b l ih =>
    intro hb
    rw [beNat_cons, List.length_cons, Nat.pow_succ]
    have h1 : beNat l < 256 ^ l.length := ih (fun x hx => hb x (List.mem_cons_of_mem b hx))
    have h2 : b + 1 ≤ 256 := hb b (List.mem_cons_self ..)
    calc b * 256 ^ l.length + beNat l < b * 256 ^ l.length + 256 ^ l.length := Nat.add_lt_add_left h1 _
      _ = (b + 1) * 256 ^ l.length := by rw [Nat.succ_mul]
      _ ≤ 256 * 256 ^ l.length := Nat.mul_le_mul_right _ h2
      _ = 256 ^ l.length * 256 := Nat.mul_comm _ _

/-- a·B + x = b·B + y with x, y < B forces a = b and x = y. -/
theorem mul_add_inj (B a b x y : Nat) (hx : x < B) (hy : y < B) (h : a * B + x = b * B + y) : a = b ∧ x = y := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  have h1 : (a * B + x) / B = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hx, Nat.zero_add]
  have h2 : (b * B + y) / B = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hy, Nat.zero_add]
  have h3 : (a * B + x) % B = x := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have h4 : (b * B + y) % B = y := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  exact ⟨by rw [← h1, ← h2, h], by rw [← h3, ← h4, h]⟩

theorem beNat_inj : ∀ (l l' : List Nat), l.length = l'.length →
    (∀ b ∈ l, b < 256) → (∀ b ∈ l', b < 256) → beNat l = beNat l' → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' hlen _ _ _
    cases l' with
    | nil => rfl
    | cons b' l' => simp at hlen
  | cons b l ih =>
    intro l' hlen hb hb' h
    cases l' with
    | nil => simp at hlen
    | cons b' l' =>
      have hl : l.length = l'.length := by simp at hlen; exact hlen
      rw [beNat_cons, beNat_cons, ← hl] at h
      have hx : beNat l < 256 ^ l.length := beNat_lt l (fun x hx => hb x (List.mem_cons_of_mem b hx))
      have hy : beNat l' < 256 ^ l.length := by
        rw [hl]; exact beNat_lt l' (fun x hx => hb' x (List.mem_cons_of_mem b' hx))
      obtain ⟨hbb, hrest⟩ := mul_add_inj _ _ _ _ _ hx hy h
      rw [hbb, ih l' hl (fun x hx => hb x (List.mem_cons_of_mem b hx)) (fun x hx => hb' x (List.mem_cons_of_mem b' hx)) hrest]

/-! ### Padding and splitting are injective -/

theorem padBlock_length (l : List Nat) (h : l.length ≤ 16) : (padBlock l).length = 16 := by
  unfold padBlock
  rw [List.length_append, List.length_replicate]
  omega

theorem padBlock_bytes (l : List Nat) (hb : ∀ b ∈ l, b < 256) : ∀ b ∈ padBlock l, b < 256 := by
  intro b hb'
  unfold padBlock at hb'
  rcases List.mem_append.mp hb' with h | h
  · exact hb b h
  · rw [(List.mem_replicate.mp h).2]; decide

theorem padBlock_inj (l l' : List Nat) (hlen : l.length = l'.length) (h : padBlock l = padBlock l') : l = l' :=
  List.append_inj_left h hlen

theorem blocks16Go_length : ∀ (fuel : Nat) (m m' : List Nat), m.length = m'.length →
    (blocks16Go fuel m).length = (blocks16Go fuel m').length := by
  intro fuel
  induction fuel with
  | zero => intro m m' _; rfl
  | succ fuel ih =>
    intro m m' hlen
    cases m with
    | nil =>
      cases m' with
      | nil => rfl
      | cons b' r' => simp at hlen
    | cons b r =>
      cases m' with
      | nil => simp at hlen
      | cons b' r' =>
        show (beNat (padBlock ((b :: r).take 16)) :: blocks16Go fuel ((b :: r).drop 16)).length
          = (beNat (padBlock ((b' :: r').take 16)) :: blocks16Go fuel ((b' :: r').drop 16)).length
        rw [List.length_cons, List.length_cons,
          ih ((b :: r).drop 16) ((b' :: r').drop 16) (by rw [List.length_drop, List.length_drop, hlen])]

theorem blocks16Go_inj : ∀ (fuel : Nat) (m m' : List Nat), m.length ≤ fuel → m.length = m'.length →
    (∀ b ∈ m, b < 256) → (∀ b ∈ m', b < 256) → blocks16Go fuel m = blocks16Go fuel m' → m = m' := by
  intro fuel
  induction fuel with
  | zero =>
    intro m m' hfuel hlen _ _ _
    cases m with
    | nil =>
      cases m' with
      | nil => rfl
      | cons b' r' => simp at hlen
    | cons b r => simp at hfuel
  | succ fuel ih =>
    intro m m' hfuel hlen hb hb' h
    cases m with
    | nil =>
      cases m' with
      | nil => rfl
      | cons b' r' => simp at hlen
    | cons b r =>
      cases m' with
      | nil => simp at hlen
      | cons b' r' =>
        have hdef : blocks16Go (fuel + 1) (b :: r) = beNat (padBlock ((b :: r).take 16)) :: blocks16Go fuel ((b :: r).drop 16) := rfl
        have hdef' : blocks16Go (fuel + 1) (b' :: r') = beNat (padBlock ((b' :: r').take 16)) :: blocks16Go fuel ((b' :: r').drop 16) := rfl
        rw [hdef, hdef'] at h
        have hhead := List.head_eq_of_cons_eq h
        have htail := List.tail_eq_of_cons_eq h
        have hlt : ((b :: r).take 16).length = ((b' :: r').take 16).length := by
          rw [List.length_take, List.length_take, hlen]
        have htake : (b :: r).take 16 = (b' :: r').take 16 := by
          apply padBlock_inj _ _ hlt
          apply beNat_inj _ _ (by rw [padBlock_length _ (by rw [List.length_take]; omega), padBlock_length _ (by rw [List.length_take]; omega)])
          · exact padBlock_bytes _ (fun x hx => hb x (List.mem_of_mem_take hx))
          · exact padBlock_bytes _ (fun x hx => hb' x (List.mem_of_mem_take hx))
          · exact hhead
        have hdrop : (b :: r).drop 16 = (b' :: r').drop 16 := by
          apply ih _ _ (by rw [List.length_drop]; simp at hfuel ⊢; omega) (by rw [List.length_drop, List.length_drop, hlen])
          · exact fun x hx => hb x (List.mem_of_mem_drop hx)
          · exact fun x hx => hb' x (List.mem_of_mem_drop hx)
          · exact htail
        rw [← List.take_append_drop 16 (b :: r), ← List.take_append_drop 16 (b' :: r'), htake, hdrop]

/-- Same length, same blocks: the same message. -/
theorem blocks16_inj (m m' : List Nat) (hlen : m.length = m'.length)
    (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256) (h : blocks16 m = blocks16 m') : m = m' := by
  unfold blocks16 at h
  rw [← hlen] at h
  exact blocks16Go_inj m.length m m' (Nat.le_refl _) hlen hb hb' h

/-- **Two different messages never share a block sequence** (C19): for messages of bytes shorter than 2^128, equal
block lists mean equal messages. -/
theorem blocksOf_injective (m m' : List Nat) (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256)
    (hl : m.length < 2 ^ 128) (hl' : m'.length < 2 ^ 128) (h : blocksOf m = blocksOf m') : m = m' := by
  unfold blocksOf at h
  have hlast := congrArg List.getLast? h
  rw [List.getLast?_concat, List.getLast?_concat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at hlast
  have hlen : m.length = m'.length := Option.some.inj hlast
  have hblocks : blocks16 m = blocks16 m' := by
    rw [hlen] at h
    exact List.append_cancel_right h
  exact blocks16_inj m m' hlen hb hb' hblocks

/-- **The shape the forgery bound asks for.** Two different messages give block lists of the same length that differ,
or block lists whose last blocks — the length blocks — differ (`coeff bs.reverse 0` in Irl/Mac.lean is that last
block). -/
theorem blocks_differ (m m' : List Nat) (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256)
    (hl : m.length < 2 ^ 128) (hl' : m'.length < 2 ^ 128) (hne : m ≠ m') :
    ((blocksOf m).length = (blocksOf m').length ∧ blocksOf m ≠ blocksOf m') ∨
      (blocksOf m').getLast? ≠ (blocksOf m).getLast? := by
  by_cases hlen : m.length = m'.length
  · left
    refine ⟨?_, ?_⟩
    · unfold blocksOf blocks16
      rw [hlen, List.length_append, List.length_append, blocks16Go_length _ m m' hlen]
    · intro h
      exact hne (blocksOf_injective m m' hb hb' hl hl' h)
  · right
    unfold blocksOf
    rw [List.getLast?_concat, List.getLast?_concat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl']
    intro h
    exact hlen (Option.some.inj h).symm

/-- The empty message is one block, its length; "a" is two. -/
example : blocksOf [] = [0] := by decide +kernel
example : blocksOf [97] = [97 * 256 ^ 15, 1] := by decide +kernel

end
end Irl
