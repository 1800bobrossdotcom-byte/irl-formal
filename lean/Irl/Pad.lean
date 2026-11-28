module

/-
The pad hides the hash (docs/formal.md section 21; claims ledger C24): a known result, the one-time pad's
perfect secrecy, in the two forms Tetelestai uses it.

mac.js's tag is r + H(k), the hash under the key k plus a pad r, both from the key book and used once. Shown the
tag of one message, what does anyone learn about H(k), and so about k? Nothing: for any hash value h and any tag
t, exactly one pad r gives h + r = t, so every hash value is consistent with the tag seen, by exactly one pad each.
With r uniform, the tag's distribution is the same whatever H(k) is. That is why the forgery bound (Irl/Mac.lean)
can let the forger choose the tag offset Δ freely: the pad cancels, and nothing about k came through the tag.

  pad_exists, pad_unique : in any field, h + r = t has exactly the one solution r = t − h;
  pad_count              : on n-bit words with XOR (GF(2^128)'s addition is XOR, as is every pad in Tetelestai),
                           of the 2^n pads exactly one maps a given word to a given word.

What stays outside Lean: that r is uniform and never reused (the key book, docs/tetelestai.md; F6.2's test).
-/
public import Irl.Field

namespace Irl

@[expose] public section

variable {F : Type} [SimpleField F]

/-- The pad t − h gives the tag t from the hash h. -/
theorem pad_exists (h t : F) : h + (t + -h) = t := by
  rw [SimpleField.add_comm t, ← SimpleField.add_assoc, SimpleField.add_neg, SimpleField.zero_add]

/-- And no other pad does. -/
theorem pad_unique (h t r : F) (hr : h + r = t) : r = t + -h := by
  have h1 : -h + (h + r) = -h + t := congrArg (fun z => -h + z) hr
  rw [← SimpleField.add_assoc, SimpleField.add_comm (-h) h, SimpleField.add_neg, SimpleField.zero_add] at h1
  rw [h1, SimpleField.add_comm]

/-- Filtering a duplicate-free list by a test exactly one of its members passes leaves exactly one. -/
theorem filter_length_one {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.Nodup → ∀ x ∈ l, p x = true → (∀ y ∈ l, p y = true → y = x) → (l.filter p).length = 1 := by
  intro l
  induction l with
  | nil => intro _ x hx; cases hx
  | cons a rest ih =>
    intro hnd x hx hpx huniq
    have hnd' := List.nodup_cons.mp hnd
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa]
      have hax : a = x := huniq a (List.mem_cons_self ..) hpa
      have hnone : rest.filter p = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy hpy
        have hyx : y = x := huniq y (List.mem_cons_of_mem a hy) hpy
        rw [hyx, ← hax] at hy
        exact hnd'.1 hy
      rw [hnone]
      rfl
    · rw [List.filter_cons_of_neg hpa]
      have hxr : x ∈ rest := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd hpx hpa
        · exact hmem
      exact ih hnd'.2 x hxr hpx (fun y hy hpy => huniq y (List.mem_cons_of_mem a hy) hpy)

/-- **The one-time pad on words.** Of the 2^n pads, exactly one takes the word m to the word c: every pair is
equally likely under a uniform pad, so c says nothing about m. -/
theorem pad_count (n m c : Nat) (hm : m < 2 ^ n) (hc : c < 2 ^ n) :
    ((List.range (2 ^ n)).filter (fun k => decide (m ^^^ k = c))).length = 1 := by
  apply filter_length_one _ _ List.nodup_range (m ^^^ c)
  · exact List.mem_range.mpr (Nat.xor_lt_two_pow hm hc)
  · exact decide_eq_true (by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])
  · intro y _ hy
    have hy' : m ^^^ y = c := of_decide_eq_true hy
    have h1 : m ^^^ (m ^^^ y) = m ^^^ c := congrArg (fun z => m ^^^ z) hy'
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
    exact h1

end
end Irl
