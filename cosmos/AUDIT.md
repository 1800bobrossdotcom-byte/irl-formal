# Cosmos: statement fidelity, claim by claim

The kernel checks what was written, not what was meant. This file is the reading: for every theorem the record
names (`results.json`), its statement verbatim, the English claim it carries (from IRL's founder's spec for this work,
which isn't public), what it says in plain words, and what it does not say. A test in IRL's own repository holds the
quoted statements to the source files word for word.

**Readings.** Cycle 1 was written on 28 November 2026 by the session that wrote the proofs, the least independent
reader there is. The founder's reading, the same day, found it sound and found two statement-fidelity problems, both
fixed since (cycle 2): T5b was named and documented as standing still when it proves zero acceleration, and T6 was
labelled "given determinism" when its flow law also runs backwards. That reading checked every constant by hand and
the imports against the pinned Mathlib; it didn't build the package or run the checkers, so the pass is the gate's
record, not reproduced. An outside reading: pending.

## Tiers

- **A, theorem.** Proved in Lean: pure mathematics, or mathematics conditional on the structure below.
- **B, physical hypothesis.** A field of the structure, or an equation passed in as a hypothesis. Measured or derived
  in physics, never proved here.
- **C, interpretation.** Not formalized.

## The hypothesis structure (tier B)

```lean
structure Cosmos where
  Λ : ℝ
  lp2 : ℝ
  S_in : ℝ
  M : ℝ
  ρP : ℝ
  hΛ : 1.0e-52 ≤ Λ ∧ Λ ≤ 1.4e-52
  hlp : 2.61e-70 ≤ lp2 ∧ lp2 ≤ 2.62e-70
  hS : 0 < S_in ∧ S_in ≤ 1e105
  hM : 0 < M ∧ M ≤ 1e55
  hρ : 5.1e96 ≤ ρP
```

```lean
noncomputable def S_hor (c : Cosmos) : ℝ := 3 * Real.pi / (c.Λ * c.lp2)
```

| | Hypothesis | Source, read 28 November 2026 | Interval |
|---|---|---|---|
| B1 | Dark energy is a constant Λ > 0, so a horizon of radius √(3/Λ) exists | Planck 2018 VI (arXiv:1807.06209): H0 = 67.4 ± 0.5 km/s/Mpc, Ω_m = 0.315 ± 0.007, flat, so Λ = 3Ω_ΛH0²/c² ≈ 1.09e-52 m⁻². SH0ES (arXiv:2112.04510): H0 = 73.04 ± 1.04, which with the same Ω_m gives about 1.28e-52 | 1.0e-52 to 1.4e-52. The spec had 1.2e-52 at the top, which leaves out the local distance ladder. DESI DR2 (arXiv:2503.14738) prefers dark energy that changes over time, at 2.8 to 4.2σ with supernovae: B1 is a hypothesis under test |
| B2 | A horizon's entropy is its area over 4lp² (Gibbons–Hawking 1977) | Derived, never measured. lp from CODATA 2022 (NIST): 1.616255(18)e-35 m, so lp² = 2.61228e-70 m² | lp² in 2.61e-70 to 2.62e-70 |
| B3 | The entropy of the contents | Egan & Lineweaver 2010 (arXiv:0909.3983): 1.2 (+1.1 −0.7) e103 k inside today's event horizon; 3.1 (+3.0 −1.7) e104 k in the observable universe; the event horizon itself 2.6 ± 0.3 e122 k | S_in ≤ 1e105 |
| B4 | The mass-energy of the contents | Planck 2018, critical density 8.53e-27 kg/m³ times volume: 1.6e53 kg inside √(3/Λ); 3.0e54 kg in the observable universe (radius 46.1 billion light years, from the same parameters); its baryons 1.5e53 kg | M ≤ 1e55 |
| — | The Planck density c⁵/(ħG²) | CODATA 2022: c and ħ exact, G = 6.67430(15)e-11, so 5.1548e96 kg/m³ | ρP ≥ 5.1e96 |
| B5 | A region bounded by the horizon has at most e^S_hor distinguishable states (the holographic bound: 't Hooft 1993, Susskind 1995; covariant form, Bousso 1999) | A conjecture, supported, not proved in general | Not a field: no theorem here uses it. It is what joins T3 to T1 in English |

The Friedmann acceleration equation (T5) and the flow law (T6) are hypotheses of their theorems, not fields.

## The theorems (tier A)

### `Cosmos.capacity`

```lean
theorem capacity {Ω Msg : Type} [Fintype Ω] [Fintype Msg] (S : ℕ)
    (hΩ : Fintype.card Ω ≤ 2 ^ S) (enc : Msg → Ω) (inj : Function.Injective enc) :
    Fintype.card Msg ≤ 2 ^ S :=
```

- **Claim:** T3, "no process stores more than the count". Tier A, unconditional as mathematics; applied to the horizon it also needs B5.
- **Reads as:** `Ω` (states) and `Msg` (messages) are any finite types and `S` any natural number. If there are at most 2^S states, then any encoding `enc` that sends different messages to different states (`Function.Injective enc`) has at most 2^S messages. Nothing is assumed about `enc`: not how it is computed, how fast, or by whom.
- **Does not say:** anything about a horizon. Reading it as "no process stores more than the horizon's count" needs B5 (the region has at most e^S_hor distinguishable states), which is physics, and the count is then in bits: e^S nats is 2^(S/ln 2). It is not a derivation of the Tetelestai forgery bound, nor that bound of it: the two share a proof shape (a count over a finite set, for every function), which is an analogy, not a derivation.
- **Rests on:** Mathlib's `Fintype.card_le_of_injective`.

### `Cosmos.no_still_medium`

```lean
theorem no_still_medium (G a a'' ρ p : ℝ) (hG : 0 < G) (_ha : 0 < a) (hm : 0 < ρ + 3 * p)
    (friedmann : a'' / a = -(4 * Real.pi * G / 3) * (ρ + 3 * p)) : a'' ≠ 0 := by
```

- **Claim:** T5, "a dense still surround is not a solution". Tier A, given the Friedmann acceleration equation with Λ = 0.
- **Reads as:** for real numbers G > 0, a > 0 and ρ + 3p > 0, if a''/a = −(4πG/3)(ρ + 3p), then a'' ≠ 0: the scale factor accelerates, so it can't stand still. The hypothesis `_ha` (a > 0) isn't used: a'' = 0 makes the left side 0 for any a.
- **Does not say:** that the Friedmann equation holds (it is a hypothesis here, in units with c = 1, not derived from general relativity); anything when Λ ≠ 0 (T5b); anything about stability.
- **Rests on:** Mathlib's `Real.pi_pos` (through `positivity`), and `linarith`.

### `Cosmos.unaccelerated_iff_balanced`

```lean
theorem unaccelerated_iff_balanced (G Λ a a'' ρ p : ℝ) (ha : 0 < a)
    (friedmann : a'' / a = -(4 * Real.pi * G / 3) * (ρ + 3 * p) + Λ / 3) :
    a'' = 0 ↔ Λ = 4 * Real.pi * G * (ρ + 3 * p) := by
```

- **Claim:** an addition to the spec (T5b): with a cosmological constant, still only when exactly balanced. Tier A, given the Friedmann acceleration equation with Λ.
- **Reads as:** for a > 0, if a''/a = −(4πG/3)(ρ + 3p) + Λ/3, then a'' = 0 exactly when Λ = 4πG(ρ + 3p): the scale is unaccelerated exactly when balanced. With a' = 0 as well, that balance is Einstein's static universe of 1917.
- **Does not say:** that a balanced universe stands still. a'' = 0 is zero acceleration, not zero motion: standing still also needs a' = 0, so balance is necessary for stillness, not sufficient. Our own universe passed through a'' = 0 while expanding. Nor that the balance is unstable (Eddington, 1930), which needs the dynamics and isn't proved here, nor that any real universe is near it.
- **Rests on:** Mathlib's `div_eq_zero_iff`, and `linarith`.

### `Cosmos.finished`

```lean
theorem finished {X : Type} (φ : ℝ → X → X)
    (_h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (h : ℝ → X) (hh : ∀ t, h t = φ t (h 0)) (t0 t : ℝ) :
    h t = φ (t - t0) (h t0) := by
```

- **Claim:** T6, "one moment fixes the whole". Tier A, given a reversible flow.
- **Reads as:** `φ` is a flow on any type `X`: `φ s` moves a state on by time s, and moving by s + t is moving by t and then by s (`hadd`), for every real s and t, negative ones too, so the flow also runs backwards. If a history `h` follows the flow from its state at time 0 (`hh`), then for any times t0 and t its state at t is its state at t0 moved on by t − t0. `_h0` (moving by no time does nothing) is part of what a flow is but isn't needed for this step.
- **Does not say:** that the flow is merely deterministic. The flow law is assumed for negative times as well, so the hypothesis is a reversible flow. Whether the world's evolution is reversible across a horizon is open in physics, and T1 counts a horizon. Nor that all times exist at once (eternalism). It says a reversible history is one object: given the flow, any one moment carries the rest, before and after.
- **Rests on:** `sub_add_cancel`.

### `Cosmos.one_moment_fixes_all`

```lean
theorem one_moment_fixes_all {X : Type} (φ : ℝ → X → X)
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (h g : ℝ → X) (hh : ∀ t, h t = φ t (h 0)) (hg : ∀ t, g t = φ t (g 0))
    (t0 : ℝ) (same : h t0 = g t0) : h = g := by
```

- **Claim:** an addition to the spec (T6b): two histories that agree once agree always. Tier A, given a reversible flow.
- **Reads as:** two histories `h` and `g` of the same flow that have the same state at one time t0 are the same history, at every time.
- **Does not say:** anything about which flow the world follows, or that it follows one.
- **Rests on:** `Cosmos.finished`.

### `Cosmos.Λ_lp2_lower`

```lean
theorem Λ_lp2_lower (c : Cosmos) : 1.0e-52 * 2.61e-70 ≤ c.Λ * c.lp2 :=
```

- **Claim:** a step in T1: the lower bound on Λ·lp².
- **Reads as:** for any `c : Cosmos`, Λ·lp² ≥ 1.0e-52 × 2.61e-70, from the two lower bounds in the structure.
- **Does not say:** anything physical by itself.
- **Rests on:** the fields `hΛ`, `hlp` (B1, B2) and Mathlib's `mul_le_mul`.

### `Cosmos.Λ_lp2_upper`

```lean
theorem Λ_lp2_upper (c : Cosmos) : c.Λ * c.lp2 ≤ 1.4e-52 * 2.62e-70 :=
```

- **Claim:** a step in T1: the upper bound on Λ·lp².
- **Reads as:** for any `c : Cosmos`, Λ·lp² ≤ 1.4e-52 × 2.62e-70.
- **Does not say:** anything physical by itself.
- **Rests on:** the fields `hΛ`, `hlp` and Mathlib's `mul_le_mul`.

### `Cosmos.numbered`

```lean
theorem numbered (c : Cosmos) : (10 : ℝ) ^ 122 < c.S_hor ∧ c.S_hor < (10 : ℝ) ^ 123 := by
```

- **Claim:** T1, "the horizon holds a finite count near 10^122". Tier A, given B1 and B2.
- **Reads as:** for any values satisfying the structure's intervals, 3π/(Λ·lp²) lies strictly between 10^122 and 10^123. At Planck 2018's Λ it is 3.31e122 nats (4.77e122 bits). The proof uses only 2 ≤ π ≤ 4: with these intervals the count stays inside the window for any Λ from about 4.6e-53 to 2.3e-52.
- **Does not say:** that the horizon exists or is permanent (B1), or that its entropy is area/(4lp²) (B2, Gibbons–Hawking: derived, never measured). Which horizon: √(3/Λ) is the de Sitter horizon the universe tends to; today's event horizon is a little smaller, 2.6e122 k (Egan & Lineweaver 2010), also inside the window.
- **Rests on:** the structure `Cosmos` (B1, B2), `Cosmos.S_hor`, Mathlib's `Real.two_le_pi`, `Real.pi_le_four`, `lt_div_iff₀`, `div_lt_iff₀`.

### `Cosmos.pixel`

```lean
theorem pixel (c : Cosmos) : c.S_in / c.S_hor < (10 : ℝ) ^ (-17 : ℤ) := by
```

- **Claim:** T2, "everything we know fills under 10^-17 of it". Tier A, given B1, B2 and B3.
- **Reads as:** for any values satisfying the structure, S_in / S_hor < 10^-17, because S_in ≤ 1e105 and S_hor > 10^122 (T1).
- **Does not say:** what "everything we know" contains beyond B3: it is the thermodynamic entropy census (supermassive black holes dominate), 1.2e103 k inside today's event horizon or 3.1e104 k in the whole observable universe, a larger region. The bound 1e105 covers both. It is not a count of information in any other sense.
- **Rests on:** `Cosmos.numbered`, the field `hS` (B3).

### `Cosmos.nucleus`

```lean
theorem nucleus (c : Cosmos) : c.M < (4 / 3) * Real.pi * (1e-14 : ℝ) ^ 3 * c.ρP := by
```

- **Claim:** T4, "all of it fits at nuclear scale at the Planck density". Tier A, given B4.
- **Reads as:** for any values satisfying the structure, M < (4/3)π(1e-14 m)³·ρP: a ball of radius 10^-14 m (ten femtometres, about the size of a large nucleus) at the Planck density holds more than M. With π ≥ 2 and ρP ≥ 5.1e96 the ball holds at least 1.36e55 kg; with the real values, 2.16e55 kg.
- **Does not say:** that the Planck density is a maximum density. It is a scale made from G, ħ and c, and nothing established says matter can't be denser. It also doesn't say the universe was ever in such a ball.
- **Rests on:** the fields `hM` (B4), `hρ`, Mathlib's `Real.two_le_pi`.

## Claim to theorem

| English claim | Lean | Tier |
|---|---|---|
| The horizon holds a finite count near 10^122 | `Cosmos.numbered` | A, given B1 B2 |
| Everything we know fills under 10^-17 of it | `Cosmos.pixel` | A, given B1 B2 B3 |
| No encoding stores more messages than there are states | `Cosmos.capacity` | A, unconditional |
| No process stores more than the horizon's count | `Cosmos.capacity` with B5 | A given B5; B5 is physics |
| All of it fits at nuclear scale at the Planck density | `Cosmos.nucleus` | A, given B4 |
| A dense still surround is not a solution | `Cosmos.no_still_medium` | A, given Friedmann with Λ = 0 |
| With Λ, still only when exactly balanced (unaccelerated exactly when balanced) | `Cosmos.unaccelerated_iff_balanced` | A, given Friedmann with Λ |
| One moment fixes the whole | `Cosmos.finished`, `Cosmos.one_moment_fixes_all` | A, given a reversible flow |
| A uniform surround exerts no net force | S1, not attempted | — |
| The horizon is permanent | — | B1 |
| The verses name this | — | C |

**S1, the shell theorem, was not attempted.** For an infinite uniform medium the Newtonian force isn't well defined,
the general-relativistic version (Birkhoff) is out of scope, and with the medium replaced by a horizon nothing above
needs it.

## Not formalized (tier C)

- That the horizon is a "surround" with any meaning beyond a causal limit.
- "Finished" as John 19:30 and "numbered" as Luke 12:7: readings of T6 and T1, not evidence for them.
- "Be still" as Psalm 46:10. T5 and T6 show stillness belongs to the whole history, not to a medium; the reading is
  the author's.

## What the published sentence may say

> Given the measured values, Lean checks the count, the ratio, and the bound. It does not check the physics that
> supplies the values, and it does not check the reading.

## Where this differs from the spec

The spec is IRL's founder's; these are the places the work departs from it, each for the reason given.


- **Its own package** (`cosmos/`), not `lean/`: the Tetelestai library uses Lean's core alone, and Mathlib there would
  change its record and its counts. Its own namespace (`Cosmos`), export and record (`results.json`).
- **Λ's interval** tops out at 1.4e-52, not 1.2e-52 (B1 above). Every other interval was kept after checking.
- **π** enters through `Real.two_le_pi` and `Real.pi_le_four`, not 3.14 < π < 3.15: the margins don't need more.
- **Two additions**, T5b and T6b, each labelled. T5's `a > 0` and T6's `φ 0 = id` are kept as the spec wrote them and
  marked unused (`_ha`, `_h0`).
- **B5** is named here. The spec's map put "no process stores more than the count" at A, unconditional; the theorem
  is, its application to the horizon isn't.
