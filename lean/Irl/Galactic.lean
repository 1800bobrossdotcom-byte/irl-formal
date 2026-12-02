module

/-
The galactic budget (docs/tetelestai.md, "The galactic budget").

A quoted claim the owner brought (2 December 2026): one reported quantum lattice algorithm, run against ML-KEM's
smallest standardised parameters, would cost more than 2^1000 operations to read a single message, and 2^1000 is more
than the universe allows: make every atom of a universe of 2^266 atoms into a universe, every atom of those into a universe
again, have every atom compute from the start of time until now, and there is not enough time.

Lean cannot prove the 2^1000 (it is an estimate for that one algorithm under its own cost model: not the cheapest attack
on ML-KEM and not a lower bound on every attack; ML-KEM-512 is NIST security category 1, nowhere near 1,000 bits)
or the physics (the inputs below are measured values, each with its source). What it can do is check the arithmetic,
and say exactly where Tetelestai stands apart from it.

Part 1, the budget, from stated inputs:
  ticks_between            : t0 / tP for the age of the universe and the Planck time, both as measured intervals,
                             lies between 8.0e60 and 8.1e60
  quote_at_2pow266_exceeds : with the quote's 2^266 atoms, three levels of them, each atom one operation per Planck
                             tick, the total is MORE than 2^1000 (2^1000.33): the picture as quoted falls short
  quote_at_1e80_holds      : with 10^80 atoms instead (2^265.75), it is less (2^999.6): the picture holds, just
  physical_budget_holds    : under stated assumptions (each elementary operation one orthogonal-state step, so at most
                             4E/h a second for mean energy E above the ground state, Margolus–Levitin; each nested
                             universe at most 1e55 kg; 2^266 atoms; the age of the universe) the modelled budget is under
                             2^1000 by more than 2^57 (log2 ≈ 942.84). Lean checks fixed arithmetic; the physics is the
                             assumptions', and the nested universes are a thought experiment, not objects
  physical_budget_general  : the same for any atom count, mass and duration up to those limits

Part 2, Tetelestai: its bounds have no budget in them.
  tetelestai_budget_free   : whatever an attacker computes from what it saw, for as long as it likes (n steps, any n),
                             a forgery it sends passes with probability at most Lmax / 2^128. Computing does not move
                             the bound at all: not 2^1000 operations, not any number. The bound rests on the key book's
                             randomness (docs/tetelestai.md), not on anything being hard to compute, so a quantum
                             computer, P = NP or a galactic constant changes nothing in it. The attacker works through
                             the classical interface: it sees one message and tag and sends one forgery. Quantum queries
                             to the MAC, entangled side information and many tries are outside the statement; so is
                             confidentiality (this bounds forgery; it encrypts nothing)
  tetelestai_randomized_budget_free : the same for an attacker that tosses coins (any finite mix of the above, its
                             coins independent of the one-time key and pad): the average is under the same bound
  tetelestai_budget_free_bytes : on real byte messages and the code's own GF(2^128) (mac_pad_security_gcm): any message
                             up to 16,777,200 bytes, mac.js's encoding (16-byte blocks and a length block), at most 2^-108
                             whatever was computed

The two kinds of safety side by side: the 2^1000 is a cost (one algorithm's, under its own model); ML-KEM's security
is a hardness claim at NIST category 1. Tetelestai's 2^-108 (for block lists up to 2^20 blocks) is a forgery
probability that no amount of computing changes. They guard different things, too: ML-KEM establishes keys for
confidentiality; the MAC refuses forgeries. Both are worth having. They are not the same claim.
-/
public import Irl.OneTime
public import Irl.BenOr

namespace Irl

@[expose] public section

/-! ### Part 1: the budget -/

/-- Seconds in a gigayear (Julian years of 365.25 days): 3.15576e16. -/
def secondsPerGyr : Nat := 31557600 * 10 ^ 9

/-- The age of the universe, Planck 2018 (13.787 ± 0.020 Gyr), as an interval in units of 1e-50 s. -/
def ageLo : Nat := 13767 * secondsPerGyr * 10 ^ 47
def ageHi : Nat := 13807 * secondsPerGyr * 10 ^ 47

/-- The Planck time, CODATA (5.391247(60)e-44 s), as an interval in units of 1e-50 s. -/
def planckLo : Nat := 5391187
def planckHi : Nat := 5391307

/-- The whole Planck ticks since the Big Bang, for any age t0 and Planck time tP in those intervals, lie between
8.0e60 and 8.1e60. T is the number of whole ticks: T·tP ≤ t0 < (T + 1)·tP. -/
theorem ticks_between (T t0 tP : Nat)
    (hT : T * tP ≤ t0) (hT1 : t0 < (T + 1) * tP)
    (h0lo : ageLo ≤ t0) (h0hi : t0 ≤ ageHi) (hplo : planckLo ≤ tP) (hphi : tP ≤ planckHi) :
    8 * 10 ^ 60 ≤ T ∧ T ≤ 81 * 10 ^ 59 := by
  constructor
  · apply Classical.byContradiction
    intro hlt
    have hle : T + 1 ≤ 8 * 10 ^ 60 := by omega
    have h1 : (T + 1) * tP ≤ (8 * 10 ^ 60) * tP := Nat.mul_le_mul_right tP hle
    have h2 : (8 * 10 ^ 60) * tP ≤ (8 * 10 ^ 60) * planckHi := Nat.mul_le_mul_left _ hphi
    have h3 : (8 * 10 ^ 60) * planckHi < ageLo := by decide
    omega
  · apply Classical.byContradiction
    intro hgt
    have hle : 81 * 10 ^ 59 + 1 ≤ T := by omega
    have h1 : (81 * 10 ^ 59 + 1) * tP ≤ T * tP := Nat.mul_le_mul_right tP hle
    have h2 : (81 * 10 ^ 59 + 1) * planckLo ≤ (81 * 10 ^ 59 + 1) * tP := Nat.mul_le_mul_left _ hplo
    have h3 : ageHi < (81 * 10 ^ 59 + 1) * planckLo := by decide
    omega

/-- The computers in the quote's picture: a universe of A atoms; each atom made a universe of A atoms; each of those
atoms made a universe of A atoms again. A · A · A atoms, each one computing. -/
def nestedAtoms (A : Nat) : Nat := A * A * A

set_option exponentiation.threshold 1100 in
/-- As quoted, 2^266 atoms and one operation per atom per Planck tick: more than 2^1000 operations. The quote's
picture, taken at its word, does not fall short of 2^1000; it passes it (log2 ≈ 1000.33). -/
theorem quote_at_2pow266_exceeds (T : Nat) (hT : 8 * 10 ^ 60 ≤ T) :
    2 ^ 1000 < nestedAtoms (2 ^ 266) * T := by
  have h : 2 ^ 1000 < nestedAtoms (2 ^ 266) * (8 * 10 ^ 60) := by decide
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ hT)

set_option exponentiation.threshold 1100 in
/-- With the more usual 10^80 atoms (log2 ≈ 265.75), the same picture stays under 2^1000 (log2 ≈ 999.6). -/
theorem quote_at_1e80_holds (T : Nat) (hT : T ≤ 81 * 10 ^ 59) :
    nestedAtoms (10 ^ 80) * T < 2 ^ 1000 := by
  have h : nestedAtoms (10 ^ 80) * (81 * 10 ^ 59) < 2 ^ 1000 := by decide
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hT) h

/-- The speed of light (exact, m/s) and Planck's constant (exact, 6.62607015e-34 J s, here in units of 1e-42 J s). -/
def lightSpeed : Nat := 299792458
def planckH : Nat := 662607015

set_option exponentiation.threshold 1100 in
/-- The budget under stated physical assumptions. Margolus–Levitin: a system of mean energy E above its ground state
takes at least h/(4E) to reach an orthogonal state; counting each elementary operation as one such step, at most 4E/h
operations a second. The
picture's universes: a universe of A atoms, every atom made a universe (A of them), every atom of those made one
again (A · A more): at most 2 · A · A universes, each holding at most M kg (the observable universe holds about
3e54 kg; the bound 1e55 is the Cosmos package's), each running for at most t s, the age of the universe. Their
operations, 2·A·A · 4·(M c²)·t / h, are fewer than 2^1000 for A = 2^266, M = 1e55 kg and t = 4.36e17 s (log2 ≈ 942.84).
The inequality is multiplied through by h so that it is one between whole numbers. -/
theorem physical_budget_holds :
    2 * (2 ^ 266 * 2 ^ 266) * (4 * (10 ^ 55 * lightSpeed ^ 2) * (436 * 10 ^ 15)) * 10 ^ 42 < 2 ^ 1000 * planckH := by
  decide

set_option exponentiation.threshold 1100 in
/-- With a factor 2^57 to spare. -/
theorem physical_budget_margin :
    2 ^ 57 * (2 * (2 ^ 266 * 2 ^ 266) * (4 * (10 ^ 55 * lightSpeed ^ 2) * (436 * 10 ^ 15)) * 10 ^ 42)
      < 2 ^ 1000 * planckH := by
  decide

/-! ### Part 2: Tetelestai's bound has no budget in it -/

variable {F : Type} [SimpleField F] [DecidableEq F]

/-- Any attacker: whatever it computes from the message and tag it saw, in n steps for any n. `attacker bs t n` is the
forgery (blocks, tag) it sends after n steps. If every forgery it could send is new (it differs from what was seen,
as `mac_pad_security` asks) and at most Lmax blocks long, then after any number of steps, galactic or not, the forgery
passes with probability at most Lmax / 2^128, over the one-time key and pad. n appears nowhere on the right. -/
theorem tetelestai_budget_free (keys pads : List F) (hk : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs : List F) (t : F) (Lmax : Nat) (hbs : bs.length ≤ Lmax)
    (attacker : List F → F → Nat → List F × F)
    (hlen : ∀ n, (attacker bs t n).1.length ≤ Lmax)
    (hnew : ∀ n, (bs.length = (attacker bs t n).1.length ∧ bs ≠ (attacker bs t n).1)
      ∨ coeff (attacker bs t n).1.reverse 0 ≠ coeff bs.reverse 0 ∨ (attacker bs t n).2 ≠ t) :
    ∀ n, macPadConditional keys pads bs t (attacker bs t n).1 (attacker bs t n).2
      ≤ (Lmax : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  intro n
  have h := mac_pad_security_gf128 keys pads hk hsize hp hall bs (attacker bs t n).1 t (attacker bs t n).2 (hnew n)
  have hmax : max bs.length (attacker bs t n).1.length ≤ Lmax := Nat.max_le.mpr ⟨hbs, hlen n⟩
  have hcast : ((max bs.length (attacker bs t n).1.length : Nat) : Rat) ≤ (Lmax : Rat) := by exact_mod_cast hmax
  have hpos : (0 : Rat) < ((2 ^ 128 : Nat) : Rat) := by exact_mod_cast (Nat.two_pow_pos 128)
  exact Rat.le_trans h (rat_div_le_div _ _ _ hpos hcast)

/-- For block lists up to 2^20 blocks: at most 2^20 / 2^128 = 1 / 2^108, for any budget. With mac.js's encoding (16-byte
blocks and one length block) that is any message of up to 16,777,200 bytes (`blocksOf_length_16MiB`), not a full
16 MiB; `tetelestai_budget_free_bytes` states it on the bytes. -/
theorem tetelestai_budget_free_16MiB (keys pads : List F) (hk : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs : List F) (t : F) (hbs : bs.length ≤ 2 ^ 20)
    (attacker : List F → F → Nat → List F × F)
    (hlen : ∀ n, (attacker bs t n).1.length ≤ 2 ^ 20)
    (hnew : ∀ n, (bs.length = (attacker bs t n).1.length ∧ bs ≠ (attacker bs t n).1)
      ∨ coeff (attacker bs t n).1.reverse 0 ≠ coeff bs.reverse 0 ∨ (attacker bs t n).2 ≠ t) :
    ∀ n, macPadConditional keys pads bs t (attacker bs t n).1 (attacker bs t n).2
      ≤ ((2 ^ 20 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  exact tetelestai_budget_free keys pads hk hsize hp hall bs t (2 ^ 20) hbs attacker hlen hnew


/-! ### Part 3: after the outside reading of 2 December -/

/-- The splitting makes at most ⌈len/16⌉ blocks. -/
theorem blocks16Go_length_le (fuel : Nat) (m : List Nat) : (blocks16Go fuel m).length ≤ (m.length + 15) / 16 := by
  induction fuel generalizing m with
  | zero => simp [blocks16Go]
  | succ fuel ih =>
    cases m with
    | nil => simp [blocks16Go]
    | cons b rest =>
      have h := ih ((b :: rest).drop 16)
      simp only [blocks16Go, List.length_cons, List.length_drop] at h ⊢
      omega

/-- mac.js's encoding of a message of B bytes is at most ⌈B/16⌉ + 1 blocks: its 16-byte blocks and the length block. -/
theorem blocksOf_length_le (m : List Nat) : (blocksOf m).length ≤ (m.length + 15) / 16 + 1 := by
  have h := blocks16Go_length_le m.length m
  simp only [blocksOf, blocks16, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Messages of up to 16,777,200 bytes (16 MiB less one block) encode to at most 2^20 blocks. -/
theorem blocksOf_length_16MiB (m : List Nat) (h : m.length ≤ 16777200) : (blocksOf m).length ≤ 2 ^ 20 := by
  have hb := blocksOf_length_le m
  have hp : (2 : Nat) ^ 20 = 1048576 := by decide
  omega

/-- On real byte messages and the code's own GF(2^128): an attacker that sees message m (bytes, at most 16,777,200 of
them) and its tag t, computes for any number of steps n, and sends a different message or tag of at most 16,777,200
bytes, gets it accepted with probability at most 2^20 / 2^128 over the one-time key and pad. -/
theorem tetelestai_budget_free_bytes (m : List Nat) (t : GF128) (hb : ∀ b ∈ m, b < 256) (hm : m.length ≤ 16777200)
    (attacker : List Nat → GF128 → Nat → List Nat × GF128)
    (hbytes : ∀ n, ∀ b ∈ (attacker m t n).1, b < 256)
    (hlen : ∀ n, (attacker m t n).1.length ≤ 16777200)
    (hnew : ∀ n, m ≠ (attacker m t n).1 ∨ (attacker m t n).2 ≠ t) :
    ∀ n, macPadConditional allGF128 allGF128 (blocksF m) t (blocksF (attacker m t n).1) (attacker m t n).2
      ≤ ((2 ^ 20 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  intro n
  have hl : m.length < 2 ^ 128 := Nat.lt_of_le_of_lt hm (by decide)
  have hl' : (attacker m t n).1.length < 2 ^ 128 := Nat.lt_of_le_of_lt (hlen n) (by decide)
  have h := mac_pad_security_gcm m (attacker m t n).1 hb (hbytes n) hl hl' t (attacker m t n).2 (hnew n)
  have hmax : max (blocksOf m).length (blocksOf (attacker m t n).1).length ≤ 2 ^ 20 :=
    Nat.max_le.mpr ⟨blocksOf_length_16MiB m hm, blocksOf_length_16MiB _ (hlen n)⟩
  have hcast : ((max (blocksOf m).length (blocksOf (attacker m t n).1).length : Nat) : Rat) ≤ ((2 ^ 20 : Nat) : Rat) := by
    exact_mod_cast hmax
  have hpos : (0 : Rat) < ((2 ^ 128 : Nat) : Rat) := by exact_mod_cast (Nat.two_pow_pos 128)
  exact Rat.le_trans h (rat_div_le_div _ _ _ hpos hcast)

/-- A weighted sum of numbers each at most B, with weights at least 0, is at most the weights' sum times B. -/
theorem weighted_sum_le (B : Rat) (l : List (Rat × Rat)) (h : ∀ x ∈ l, 0 ≤ x.1 ∧ x.2 ≤ B) :
    (l.map (fun x => x.1 * x.2)).sum ≤ (l.map (fun x => x.1)).sum * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    have hm : 0 ≤ x.1 * (B - x.2) := Rat.mul_nonneg hx.1 (by grind)
    simp only [List.map_cons, List.sum_cons]
    grind

/-- An attacker that tosses coins: a finite mix of deterministic attackers (each a function of the step count, the
message and tag it saw being fixed), the c-th chosen with probability w_c, the coins independent of the one-time key
and pad. Its chance of a forgery accepted, the mix's average, is at most Lmax / 2^128 after any number of steps. -/
theorem tetelestai_randomized_budget_free (keys pads : List F) (hk : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs : List F) (t : F) (Lmax : Nat) (hbs : bs.length ≤ Lmax)
    (coins : List (Rat × (Nat → List F × F)))
    (hw : ∀ c ∈ coins, 0 ≤ c.1) (hsum : (coins.map (fun c => c.1)).sum = 1)
    (hlen : ∀ c ∈ coins, ∀ n, (c.2 n).1.length ≤ Lmax)
    (hnew : ∀ c ∈ coins, ∀ n, (bs.length = (c.2 n).1.length ∧ bs ≠ (c.2 n).1)
      ∨ coeff (c.2 n).1.reverse 0 ≠ coeff bs.reverse 0 ∨ (c.2 n).2 ≠ t) :
    ∀ n, (coins.map (fun c => c.1 * macPadConditional keys pads bs t (c.2 n).1 (c.2 n).2)).sum
      ≤ (Lmax : Rat) / ((2 ^ 128 : Nat) : Rat) := by
  intro n
  have h := weighted_sum_le ((Lmax : Rat) / ((2 ^ 128 : Nat) : Rat))
    (coins.map (fun c => (c.1, macPadConditional keys pads bs t (c.2 n).1 (c.2 n).2))) (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact ⟨hw c hc, tetelestai_budget_free keys pads hk hsize hp hall bs t Lmax hbs (fun _ _ k => c.2 k)
        (hlen c hc) (hnew c hc) n⟩)
  simp only [List.map_map, Function.comp_def] at h
  rw [hsum, Rat.one_mul] at h
  exact h

set_option exponentiation.threshold 1100 in
/-- `physical_budget_holds` for any atom count A ≤ 2^266, mass M ≤ 1e55 kg a universe, duration t ≤ 4.36e17 s and
Planck's constant h at least its value: the modelled budget stays under 2^1000 throughout. -/
theorem physical_budget_general (A M t h : Nat) (hA : A ≤ 2 ^ 266) (hM : M ≤ 10 ^ 55) (ht : t ≤ 436 * 10 ^ 15)
    (hh : planckH ≤ h) :
    2 * (A * A) * (4 * (M * lightSpeed ^ 2) * t) * 10 ^ 42 < 2 ^ 1000 * h := by
  have h1 : A * A ≤ 2 ^ 266 * 2 ^ 266 := Nat.mul_le_mul hA hA
  have h2 : M * lightSpeed ^ 2 ≤ 10 ^ 55 * lightSpeed ^ 2 := Nat.mul_le_mul_right _ hM
  have h3 : 4 * (M * lightSpeed ^ 2) * t ≤ 4 * (10 ^ 55 * lightSpeed ^ 2) * (436 * 10 ^ 15) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2) ht
  have h4 : 2 * (A * A) * (4 * (M * lightSpeed ^ 2) * t) * 10 ^ 42
      ≤ 2 * (2 ^ 266 * 2 ^ 266) * (4 * (10 ^ 55 * lightSpeed ^ 2) * (436 * 10 ^ 15)) * 10 ^ 42 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h3)
  exact Nat.lt_of_le_of_lt h4 (Nat.lt_of_lt_of_le physical_budget_holds (Nat.mul_le_mul_left _ hh))

end
end Irl
