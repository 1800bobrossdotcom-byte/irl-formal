module

/-
GF(2^128) is a field, and the generic theorems meet the code's loops (docs/formal.md section 26; claims ledger C28).

The elements are the numbers below 2^128 (`GF128`), addition XOR, multiplication Gcm.lean's `mulmod gcmPoly` — the
shift-and-reduce loop field.js runs and the vectors (Irl/Vectors.lean) pin to mac.js by bytes — and the inverse
Euclid's (`pinv`, Irl/Gf2Inv.lean). Stages 1 to 3 give every `SimpleField` axiom, the last under the hypothesis that
gcmPoly is irreducible, carried as the class `GcmIrreducible`; Irl/BenOr.lean proves it and makes the class an instance
(ledger C17). With the instance, the joins that until now were made by reading are theorems:

  hornerFold_val     : Mac.lean's hornerFold over GF128, plus the pad, is macTagMod on the elements' numbers;
  blocksF_differ     : two different byte messages give block lists in the shape the forgery bound asks for;
  macView_bytes      : the forger's view test is "macTagMod gcmPoly k r 0 (blocksOf m) = t", the function the vectors
                       pin to mac.js;
  mac_pad_security_bytes : F6.3 for byte messages, the key and the pad drawn from all of GF(2^128);
  gf128_char2        : the field has characteristic 2, which the AMD bound needs;
  amdTag_val         : Amd.lean's amdTag over GF128 is amdTagMod on the elements' numbers, the loop the vectors pin to
                       shares.js;
  amdPasses_val      : the tamper check, on those numbers;
  amd_tamper_security_field : F6.5 with x drawn from all of GF(2^128).

What stays outside Lean after this and Irl/BenOr.lean: that (k, r) is
uniform and used once (the key book, C18), and that field.js and mac.js are the loops the vectors pin them to beyond
the sixteen vectors (SPARK's twin and the vectors, C3, C5, C23).
-/
public import Irl.Gf2Inv
public import Irl.OneTime
public import Irl.Blocks

namespace Irl

@[expose] public section

/- The elaborator must not unfold the 128-step loop while checking definitional equalities below (it would exhaust its
recursion depth); the kernel still computes it in the examples at the end. -/
attribute [local irreducible] mulmod mulmodGo xtimes

/-- GF(2^128)'s elements as the code holds them: the numbers below 2^128 (the same subtype as docs/open-problems.md's
`Gf128`, so its targets are about this type). -/
abbrev GF128 : Type := { a : Nat // a < 2 ^ 128 }

namespace GF128

theorem ext {a b : GF128} (h : a.val = b.val) : a = b := Subtype.ext h

instance : Zero GF128 := ⟨⟨0, Nat.two_pow_pos 128⟩⟩
instance : One GF128 := ⟨⟨1, Nat.one_lt_two_pow (by decide)⟩⟩
instance : Add GF128 := ⟨fun a b => ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.property b.property⟩⟩
instance : Sub GF128 := ⟨fun a b => ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.property b.property⟩⟩
instance : Neg GF128 := ⟨fun a => a⟩
instance : Mul GF128 := ⟨fun a b => ⟨mulmod gcmPoly a.val b.val, mulmod_gcm_lt _ _ a.property b.property⟩⟩

/-- The inverse: Euclid's algorithm on gcmPoly and the element (Irl/Gf2Inv.lean). -/
def inv (a : GF128) : GF128 := ⟨pinv gcmPoly a.val, pinv_gcm_lt a.val⟩

/-- Any number, reduced to an element (the identity below 2^128). -/
def ofNat (n : Nat) : GF128 := ⟨n % 2 ^ 128, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem val_ofNat_of_lt (n : Nat) (h : n < 2 ^ 128) : (ofNat n).val = n := Nat.mod_eq_of_lt h

theorem ofNat_val (a : GF128) : ofNat a.val = a := ext (Nat.mod_eq_of_lt a.property)

theorem val_zero : (0 : GF128).val = 0 := rfl
theorem val_one : (1 : GF128).val = 1 := rfl
theorem val_add (a b : GF128) : (a + b).val = a.val ^^^ b.val := rfl
theorem val_mul (a b : GF128) : (a * b).val = mulmod gcmPoly a.val b.val := by
  show Subtype.val ⟨mulmod gcmPoly a.val b.val, mulmod_gcm_lt _ _ a.property b.property⟩ = _
  rfl
theorem val_inv (a : GF128) : (inv a).val = pinv gcmPoly a.val := rfl

end GF128

/-- The hypothesis the field rests on: GCM's polynomial is irreducible over GF(2). Irl/BenOr.lean proves it
(`gcm_poly_irreducible`, ledger C17) and makes this class an instance (`gcmIrreducible`). -/
class GcmIrreducible : Prop where
  irr : Irreducible gcmPoly

/-- **GF(2^128) is a field**, under gcmPoly's irreducibility: the numbers below 2^128 with XOR and the code's `mulmod`. -/
instance gf128Field [GcmIrreducible] : SimpleField GF128 where
  toAdd := inferInstance
  toSub := inferInstance
  toMul := inferInstance
  toNeg := inferInstance
  toZero := inferInstance
  toOne := inferInstance
  inv := GF128.inv
  add_assoc a b c := GF128.ext (Nat.xor_assoc _ _ _)
  add_comm a b := GF128.ext (Nat.xor_comm _ _)
  zero_add a := GF128.ext (Nat.zero_xor _)
  add_neg a := GF128.ext (Nat.xor_self _)
  sub_eq a b := GF128.ext rfl
  mul_assoc a b c := GF128.ext (by rw [GF128.val_mul, GF128.val_mul, GF128.val_mul, GF128.val_mul]; exact mulmod_gcm_assoc _ _ _ a.property b.property c.property)
  mul_comm a b := GF128.ext (by rw [GF128.val_mul, GF128.val_mul]; exact mulmod_gcm_comm _ _ a.property b.property)
  one_mul a := GF128.ext (by rw [GF128.val_mul]; exact mulmod_gcm_one _ a.property)
  left_distrib a b c := GF128.ext (by rw [GF128.val_mul, GF128.val_add, GF128.val_add, GF128.val_mul, GF128.val_mul]; exact mulmod_gcm_xor _ _ _ a.property b.property c.property)
  zero_ne_one h := absurd (congrArg Subtype.val h) (by decide)
  mul_inv_cancel a ha := GF128.ext (by
    show (a * GF128.inv a).val = (1 : GF128).val
    rw [GF128.val_mul, GF128.val_inv]
    exact mulmod_gcm_inv GcmIrreducible.irr a.val (fun h0 => ha (GF128.ext h0)) a.property)

/-! ### The MAC's loop is hornerFold -/

/-- **Mac.lean's hornerFold, plus the pad, is Gcm.lean's macTagMod** on the elements' numbers. -/
theorem hornerFold_val [GcmIrreducible] (k r : GF128) : ∀ (bs : List GF128) (acc : GF128),
    (hornerFold k acc bs + r).val = macTagMod gcmPoly k.val r.val acc.val (bs.map Subtype.val) := by
  intro bs
  induction bs with
  | nil => intro acc; rfl
  | cons b rest ih =>
    intro acc
    show (hornerFold k ((acc + b) * k) rest + r).val
      = macTagMod gcmPoly k.val r.val (mulmod gcmPoly (acc.val ^^^ b.val) k.val) (rest.map Subtype.val)
    rw [ih ((acc + b) * k), GF128.val_mul, GF128.val_add]

/-! ### The blocks of a byte message, as elements -/

/-- Every block of a byte message is below 2^128: sixteen bytes read big-endian, or the length mod 2^128. -/
theorem blocks16Go_lt : ∀ (fuel : Nat) (m : List Nat), (∀ b ∈ m, b < 256) → ∀ x ∈ blocks16Go fuel m, x < 2 ^ 128 := by
  intro fuel
  induction fuel with
  | zero => intro m _ x hx; cases hx
  | succ fuel ih =>
    intro m hb x hx
    cases m with
    | nil => cases hx
    | cons b r =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hlen : (padBlock ((b :: r).take 16)).length = 16 := padBlock_length _ (by rw [List.length_take]; omega)
        have hlt := beNat_lt (padBlock ((b :: r).take 16))
          (padBlock_bytes ((b :: r).take 16) (fun y (hy : y ∈ (b :: r).take 16) => hb y (List.mem_of_mem_take hy)))
        rw [hlen] at hlt
        exact Nat.lt_of_lt_of_eq hlt (by decide)
      · exact ih _ (fun y hy => hb y (List.mem_of_mem_drop hy)) x hx'

theorem blocksOf_lt (m : List Nat) (hb : ∀ b ∈ m, b < 256) : ∀ x ∈ blocksOf m, x < 2 ^ 128 := by
  intro x hx
  unfold blocksOf blocks16 at hx
  rcases List.mem_append.mp hx with h | h
  · exact blocks16Go_lt _ _ hb x h
  · rw [List.mem_singleton.mp h]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- mac.js's blocks of a byte message, as field elements. -/
def blocksF (m : List Nat) : List GF128 := (blocksOf m).map GF128.ofNat

theorem blocksF_map_val (m : List Nat) (hb : ∀ b ∈ m, b < 256) : (blocksF m).map Subtype.val = blocksOf m := by
  unfold blocksF
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (blocksOf m)]
  apply List.map_congr_left
  intro x hx
  exact GF128.val_ofNat_of_lt x (blocksOf_lt m hb x hx)

theorem blocksF_length (m : List Nat) : (blocksF m).length = (blocksOf m).length := List.length_map _

/-- **Two different byte messages give block lists in the shape the forgery bound asks for:** the same length and
different, or different last blocks (the length blocks). -/
theorem blocksF_differ [GcmIrreducible] (m m' : List Nat) (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256)
    (hl : m.length < 2 ^ 128) (hl' : m'.length < 2 ^ 128) (hne : m ≠ m') :
    ((blocksF m).length = (blocksF m').length ∧ blocksF m ≠ blocksF m') ∨
      coeff (blocksF m').reverse 0 ≠ coeff (blocksF m).reverse 0 := by
  by_cases hlen : m.length = m'.length
  · left
    refine ⟨?_, ?_⟩
    · rw [blocksF_length, blocksF_length]
      unfold blocksOf blocks16
      rw [hlen, List.length_append, List.length_append, blocks16Go_length _ m m' hlen]
    · intro h
      have h2 := congrArg (List.map Subtype.val) h
      rw [blocksF_map_val m hb, blocksF_map_val m' hb'] at h2
      exact hne (blocksOf_injective m m' hb hb' hl hl' h2)
  · right
    have hlast : ∀ (x : List Nat), coeff (blocksF x).reverse 0 = GF128.ofNat (x.length % 2 ^ 128) := by
      intro x
      unfold blocksF blocksOf
      rw [List.map_append, List.map_cons, List.map_nil]
      exact coeff_reverse_zero_last _ _
    rw [hlast, hlast, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl']
    intro h
    have := congrArg Subtype.val h
    rw [GF128.val_ofNat_of_lt _ hl', GF128.val_ofNat_of_lt _ hl] at this
    exact hlen this.symm

/-! ### The forger's view, in the code's own terms -/

/-- **The view test is mac.js's tag test:** the state (k, r) gives the message m the tag t exactly when
macTagMod gcmPoly k r 0 (blocksOf m) = t — the function the vectors pin to mac.js by bytes. -/
theorem macView_bytes [GcmIrreducible] (m : List Nat) (hb : ∀ b ∈ m, b < 256) (t k r : GF128) :
    macView (blocksF m) t (k, r) = decide (macTagMod gcmPoly k.val r.val 0 (blocksOf m) = t.val) := by
  unfold macView
  apply decide_eq_decide.mpr
  constructor
  · intro h
    have := congrArg Subtype.val h
    rw [hornerFold_val k r (blocksF m) 0, blocksF_map_val m hb] at this
    exact this
  · intro h
    apply GF128.ext
    rw [hornerFold_val k r (blocksF m) 0, blocksF_map_val m hb]
    exact h

/-! ### All of GF(2^128), as a list -/

/-- Every element once. -/
def allGF128 : List GF128 := (List.range (2 ^ 128)).map GF128.ofNat

theorem pairwiseNeq_of_nodup {α : Type} : ∀ (l : List α), l.Nodup → PairwiseNeq l := by
  intro l
  induction l with
  | nil => intro _; exact trivial
  | cons a rest ih =>
    intro h
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp h
    exact ⟨fun b hb hab => ha (hab ▸ hb), ih hrest⟩

theorem pairwiseNeq_map {α β : Type} (f : α → β) : ∀ (l : List α),
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → PairwiseNeq l → PairwiseNeq (l.map f) := by
  intro l
  induction l with
  | nil => intro _ _; exact trivial
  | cons a rest ih =>
    intro hinj h
    obtain ⟨ha, hrest⟩ := h
    refine ⟨?_, ih (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) hrest⟩
    intro y hy hay
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact ha b hb (hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hay)

/-- The facts about `allGF128`, proved for every size n first so that nothing ever looks inside `List.range (2^128)`. -/
theorem range_map_length (n : Nat) : ((List.range n).map GF128.ofNat).length = n := by
  rw [List.length_map, List.length_range]

theorem range_map_pairwiseNeq (n : Nat) (hn : n ≤ 2 ^ 128) : PairwiseNeq ((List.range n).map GF128.ofNat) := by
  have hinj : ∀ a ∈ List.range n, ∀ b ∈ List.range n, GF128.ofNat a = GF128.ofNat b → a = b := by
    intro a ha b hb h
    have := congrArg Subtype.val h
    rw [GF128.val_ofNat_of_lt a (Nat.lt_of_lt_of_le (List.mem_range.mp ha) hn),
      GF128.val_ofNat_of_lt b (Nat.lt_of_lt_of_le (List.mem_range.mp hb) hn)] at this
    exact this
  exact pairwiseNeq_map GF128.ofNat (List.range n) hinj (pairwiseNeq_of_nodup (List.range n) List.nodup_range)

theorem range_map_complete (x : GF128) : x ∈ (List.range (2 ^ 128)).map GF128.ofNat :=
  List.mem_map.mpr ⟨x.val, List.mem_range.mpr x.property, GF128.ofNat_val x⟩

/- Checking `PairwiseNeq allGF128` against itself must not unfold the predicate's recursion over a 2^128-element list;
from here on the predicate is opaque to the elaborator (the lemmas above have already looked inside it). -/
attribute [local irreducible] PairwiseNeq

theorem allGF128_length : allGF128.length = 2 ^ 128 := range_map_length (2 ^ 128)

theorem allGF128_pairwiseNeq : PairwiseNeq allGF128 := range_map_pairwiseNeq (2 ^ 128) (Nat.le_refl _)

theorem allGF128_complete (x : GF128) : x ∈ allGF128 := range_map_complete x

/-! ### F6.3 for mac.js, end to end -/

/-- **F6.3 for byte messages in GF(2^128) as the code computes it.** The key and the pad are drawn from all of GF(2^128);
the forger saw one message's tag and sends another message (or the same one with another tag); among the states
consistent with the view — "macTagMod gcmPoly k r 0 (blocksOf m) = t", by `macView_bytes` — the fraction that make the
forgery pass is at most max(L, L′)/2^128, L and L′ the block counts. Under gcmPoly's irreducibility; the uniform draw
is outside Lean (C18). -/
theorem mac_pad_security_bytes [GcmIrreducible] (m m' : List Nat) (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256)
    (hl : m.length < 2 ^ 128) (hl' : m'.length < 2 ^ 128) (t t' : GF128) (hdiff : m ≠ m' ∨ t' ≠ t) :
    macPadConditional allGF128 allGF128 (blocksF m) t (blocksF m') t'
      ≤ ((max (blocksOf m).length (blocksOf m').length : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  rw [← blocksF_length, ← blocksF_length]
  have hd : ((blocksF m).length = (blocksF m').length ∧ blocksF m ≠ blocksF m') ∨
      coeff (blocksF m').reverse 0 ≠ coeff (blocksF m).reverse 0 ∨ t' ≠ t := by
    rcases hdiff with hne | ht
    · rcases blocksF_differ m m' hb hb' hl hl' hne with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ht)
  exact mac_pad_security_gf128 allGF128 allGF128 allGF128_pairwiseNeq allGF128_length allGF128_pairwiseNeq
    allGF128_complete (blocksF m) (blocksF m') t t' hd

/-! ### The AMD tag in GF(2^128) as the code computes it (the outside reading's AMD chain, 1 December 2026) -/

/-- GF(2^128) has characteristic 2: an element added to itself is 0 (addition is XOR). -/
theorem gf128_char2 : ∀ b : GF128, b + b = 0 := by
  intro b
  apply GF128.ext
  rw [GF128.val_add, GF128.val_zero, Nat.xor_self]

theorem powF_val [GcmIrreducible] (x : GF128) : ∀ n, (powF x n).val = powmod gcmPoly x.val n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (x * powF x n).val = mulmod gcmPoly (powmod gcmPoly x.val n) x.val
    rw [GF128.val_mul, mulmod_gcm_comm _ _ x.property (powF x n).property, ih]

/-- Σ s_i · x^(n+i+1), the s part of the AMD tag from position n. -/
def amdSum [GcmIrreducible] (x : GF128) : List GF128 → Nat → GF128
  | [], _ => 0
  | a :: t, n => a * powF x (n + 1) + amdSum x t (n + 1)

theorem amdSum_eq [GcmIrreducible] (x : GF128) : ∀ (s : List GF128) (n : Nat),
    amdSum x s n = powF x n * (x * evalPoly s x) := by
  intro s
  induction s with
  | nil => intro n; show (0 : GF128) = powF x n * (x * 0); rw [sf_mul_zero, sf_mul_zero]
  | cons a t ih =>
    intro n
    show a * powF x (n + 1) + amdSum x t (n + 1) = powF x n * (x * (a + x * evalPoly t x))
    rw [ih (n + 1)]
    show a * (x * powF x n) + (x * powF x n) * (x * evalPoly t x) = powF x n * (x * (a + x * evalPoly t x))
    have h1 : a * (x * powF x n) = powF x n * (x * a) := by
      rw [← SimpleField.mul_assoc, SimpleField.mul_comm a x, SimpleField.mul_comm (x * a) (powF x n)]
    have h2 : (x * powF x n) * (x * evalPoly t x) = powF x n * (x * (x * evalPoly t x)) := by
      rw [SimpleField.mul_comm x (powF x n), SimpleField.mul_assoc]
    rw [SimpleField.left_distrib x, SimpleField.left_distrib (powF x n), h1, h2]

theorem amdSum_fold [GcmIrreducible] (x : GF128) : ∀ (s : List GF128) (n acc : Nat),
    (((s.map Subtype.val).zipIdx n).map (fun ⟨si, i⟩ => mulmod gcmPoly si (powmod gcmPoly x.val (i + 1)))).foldl
      (fun acc t => acc ^^^ t) acc = acc ^^^ (amdSum x s n).val := by
  intro s
  induction s with
  | nil => intro n acc; simp [amdSum, GF128.val_zero]
  | cons a t ih =>
    intro n acc
    rw [List.map_cons, List.zipIdx_cons, List.map_cons, List.foldl_cons, ih (n + 1)]
    show (acc ^^^ mulmod gcmPoly a.val (powmod gcmPoly x.val (n + 1))) ^^^ (amdSum x t (n + 1)).val
      = acc ^^^ (a * powF x (n + 1) + amdSum x t (n + 1)).val
    rw [GF128.val_add, GF128.val_mul, powF_val, Nat.xor_assoc]

/-- **shares.js's AMD tag, as Lean computes it on real elements, is the AMD tag of the theorems**: for any s and x in
GF(2^128), `amdTagMod gcmPoly` (the loop the vectors pin to shares.js) gives the value of `amdTag`. -/
theorem amdTag_val [GcmIrreducible] (s : List GF128) (x : GF128) :
    (amdTag s x).val = amdTagMod gcmPoly (s.map Subtype.val) x.val := by
  unfold amdTagMod
  rw [amdSum_fold x s 0, amdTag_spec, GF128.val_add, List.length_map, powF_val, amdSum_eq,
    show powF x 0 = (1 : GF128) from rfl, SimpleField.one_mul, Nat.xor_comm]

/-- **The tamper check, in the code's terms**: a changed encoding (s′, x moved by a, the tag by c) passes the AMD check
at x exactly when the loop on the numbers says so. -/
theorem amdPasses_val [GcmIrreducible] (s s' : List GF128) (a c x : GF128) :
    amdPasses s s' a c x = decide (amdTagMod gcmPoly (s'.map Subtype.val) (x.val ^^^ a.val) =
      amdTagMod gcmPoly (s.map Subtype.val) x.val ^^^ c.val) := by
  unfold amdPasses
  have h : (amdTag s' (x + a) = amdTag s x + c) ↔ (amdTagMod gcmPoly (s'.map Subtype.val) (x.val ^^^ a.val) =
      amdTagMod gcmPoly (s.map Subtype.val) x.val ^^^ c.val) := by
    rw [Subtype.ext_iff, GF128.val_add, amdTag_val, amdTag_val, GF128.val_add]
  exact decide_eq_decide.mpr h

/-- **F6.5 in GF(2^128) as the code computes it**: x drawn from all of GF(2^128), an encoding of d blocks (d odd), and a
change fixed independently of x, not all three parts unchanged: it passes the check for at most d + 1 of the 2^128
values of x. Under gcmPoly's irreducibility (Irl/BenOr.lean proves it: `amd_tamper_security_gcm`). -/
theorem amd_tamper_security_field [GcmIrreducible] (d : Nat) (hodd : d % 2 = 1) (s s' : List GF128)
    (hs : s.length = d) (hs' : s'.length = d) (a c : GF128) (hoff : ¬(s' = s ∧ a = 0 ∧ c = 0)) :
    amdTamperProbability allGF128 s s' a c ≤ ((d + 1 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  exact amd_tamper_probability_gf128 gf128_char2 d hodd s s' hs hs' a c hoff allGF128 allGF128_pairwiseNeq
    allGF128_length

/-- The kernel computes in the field's own terms: x · x^127 = x^7 + x^2 + x + 1, and x · x⁻¹ = 1. -/
example : ((⟨2, by decide +kernel⟩ : GF128) * ⟨1 <<< 127, by decide +kernel⟩).val = 135 := by decide +kernel
example : ((⟨2, by decide +kernel⟩ : GF128) * GF128.inv ⟨2, by decide +kernel⟩).val = 1 := by decide +kernel

end
end Irl
