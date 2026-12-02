module

/-
The galactic budget (docs/tetelestai.md, "The galactic budget").

A quoted estimate the owner brought (2 December 2026, not checked here): one quantum lattice attack on ML-KEM's
smallest standardised parameters would take 2^1000 operations to read a single message, and 2^1000 is more than the
universe allows: make every atom of a universe of 2^266 atoms into a universe, every atom of those into a universe
again, have every atom compute from the start of time until now, and there is not enough time.

Lean cannot prove the 2^1000 (it is cryptanalysts' estimate of one known attack, not a lower bound on every attack)
or the physics (the inputs below are measured values, each with its source). What it can do is check the arithmetic,
and say exactly where Tetelestai stands apart from it.

Part 1, the budget, from stated inputs:
  ticks_between            : t0 / tP for the age of the universe and the Planck time, both as measured intervals,
                             lies between 8.0e60 and 8.1e60
  quote_at_2pow266_exceeds : with the quote's 2^266 atoms, three levels of them, each atom one operation per Planck
                             tick, the total is MORE than 2^1000 (2^1000.33): the picture as quoted falls short
  quote_at_1e80_holds      : with 10^80 atoms instead (2^265.75), it is less (2^999.6): the picture holds, just
  physical_budget_holds    : computers that obey physics (Margolus–Levitin: at most 4E/h operations a second for
                             energy E), each nested universe holding at most 1e55 kg, 2^266 atoms, the age of the
                             universe: under 2^1000 by a factor of more than 2^57

Part 2, Tetelestai: its bounds have no budget in them.
  tetelestai_budget_free   : whatever an attacker computes from what it saw, for as long as it likes (n steps, any n),
                             a forgery it sends passes with probability at most Lmax / 2^128. Computing does not move
                             the bound at all: not 2^1000 operations, not any number. The bound rests on the key book's
                             randomness (docs/tetelestai.md), not on anything being hard to compute, so a quantum
                             computer, P = NP or a galactic constant changes nothing in it.

The two kinds of safety side by side: ML-KEM's 2^1000 is a cost (one attack's, if the estimate is right and no better
attack exists); Tetelestai's 2^-108 (for messages up to 2^20 blocks) is a probability that no amount of computing
changes. Both are worth having. They are not the same claim.
-/
public import Irl.OneTime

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
/-- Computers that obey physics. Margolus–Levitin: a system of energy E does at most 4E/h operations a second. The
picture's universes: a universe of A atoms, every atom made a universe (A of them), every atom of those made one
again (A · A more): at most 2 · A · A universes, each holding at most M kg (the observable universe holds about
3e54 kg; the bound 1e55 is the Cosmos package's), each running for at most t s, the age of the universe. Their
operations, 2·A·A · 4·(M c²)·t / h, are fewer than 2^1000 for A = 2^266, M = 1e55 kg and t = 4.36e17 s (log2 ≈ 942.4).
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

/-- For messages up to 2^20 blocks (16 MiB of 16-byte blocks): at most 2^20 / 2^128 = 1 / 2^108, for any budget. -/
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

end
end Irl
