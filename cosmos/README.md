# Cosmos: the horizon count, the pixel and one moment, given the measured values

The cosmological companion to [Finished and numbered](https://irl.ing/blog/finished-and-numbered/), in Lean 4.35.0 on
Mathlib v4.35.0. It's apart from `../lean` (which uses Lean's core alone) so that library's counts don't change.

Physics enters only as the fields of one structure, `Cosmos`, which carries the measured values as intervals. Every
theorem is "given these". Proved:

- **`numbered`**: the horizon count 3π/(Λ·lp²) lies between 10^122 and 10^123 nats (3.31e122 at Planck 2018's Λ).
- **`pixel`**: the contents' entropy fills under 10^-17 of it.
- **`nucleus`**: all the mass-energy, at the Planck density, fits in a ball of radius 10^-14 m.
- **`capacity`**, unconditional: no injective encoding stores more messages than there are states.
- **`no_still_medium`**: given the Friedmann acceleration equation with no cosmological constant, matter with
  ρ + 3p > 0 can't stand still; **`unaccelerated_iff_balanced`**: with one, the scale is unaccelerated (a'' = 0)
  exactly when Λ = 4πG(ρ + 3p). That is zero acceleration, not zero motion: balance is necessary for stillness, not
  sufficient.
- **`finished`**: for a reversible flow (its law holds for negative times too), the state at one moment fixes the whole
  history; **`one_moment_fixes_all`**: two histories that agree once agree always. Reversible is more than deterministic,
  and whether the world's evolution is reversible across a horizon is open in physics.

Each rests on Lean's three standard axioms only. [`ARTICLE.md`](ARTICLE.md) is the post that explains it for a general reader, [first published on IRL's blog](https://irl.ing/blog/the-horizon-numbered/). [`AUDIT.md`](AUDIT.md) quotes every statement, says what it does and
doesn't say, gives each constant's source, and names the hypothesis that joins `capacity` to the horizon count (the
holographic bound, a conjecture). It has been read by the session that wrote the proofs and by the founder, who found
two statement problems, both fixed; an outside reading is open. `results.json` is the record of IRL's run, timestamped
in Bitcoin with OpenTimestamps (`results.json.ots`). It counts 16 of the package's own theorems: the ten named, and six
Lean makes itself, listed under `export.generated` (one for each hypothesis field of `Cosmos`, `Cosmos.hΛ` and the
rest, and a side proof split out of the definition `S_hor`).

## How to check it

With Lean 4.35.0's `bin` directory on `PATH` (`../lean/README.md`, step 1):

```
cd cosmos
lake exe cache get .lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean .lake/packages/mathlib/Mathlib/Data/Fintype/Card.lean
lake build
node ../verify.mjs axioms cosmos
```

The first line fetches Mathlib and its compiled files, only those these imports need (about 2,000 modules, 1.6 GB).
Then the six checker runs IRL's gate makes, on the ten named theorems and everything they depend on, through Mathlib
down to Lean's core (15,551 declarations):

```
lake env leanchecker Cosmos
lake env leanchecker-paranoid Cosmos
lake env leanexport Cosmos -- $(node -p 'Object.keys(require("./results.json").theorems).join(" ")') > .lake/export.ndjson
con-leche --verified .lake/export.ndjson
con-ron --verified .lake/export.ndjson
printf '{"export_file_path":"%s","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound","Lean.trustCompiler","Lean.ofReduceBool","Lean.ofReduceNat"],"unpermitted_axiom_hard_error":false,"nat_extension":true,"string_extension":true}' "$PWD/.lake/export.ndjson" > nanoda.json
nanoda_bin nanoda.json
LEAN_ABORT_ON_PANIC=1 lean4lean --import .lake/export.ndjson
```

Not the whole environment the imports bring in (300,164 declarations, most of them nothing these proofs use): nanoda
needs more than 15 GB of memory for that.

## What a pass means, and what it doesn't

A pass means the proofs prove the statements as written. It doesn't check the physics that supplies the values, and
it doesn't check any reading of them. In the words the work allows itself: given the measured values, Lean checks the
count, the ratio and the bound.

Constants, checked against their sources on 28 November 2026 (the reasoning is in [`AUDIT.md`](AUDIT.md)):

| Field | Source | Interval in `Cosmos` |
|---|---|---|
| Λ | Planck 2018: H0 67.4 ± 0.5, Ω_m 0.315 ± 0.007, so Λ ≈ 1.09e-52 m⁻²; SH0ES 2022 H0 73.04 ± 1.04 gives about 1.28e-52 | 1.0e-52 to 1.4e-52 (the spec had 1.2e-52, which leaves out the local distance ladder) |
| lp² | CODATA 2022: lp = 1.616255(18)e-35 m, lp² = 2.61228e-70 m² | 2.61e-70 to 2.62e-70 |
| S_in | Egan & Lineweaver 2010: 1.2 (+1.1 −0.7) e103 k inside today's event horizon; 3.1 (+3.0 −1.7) e104 k in the observable universe | at most 1e105 |
| M | Planck 2018, critical density times volume: 1.6e53 kg inside √(3/Λ); 3.0e54 kg in the observable universe (radius 46.1 Gly); baryons there 1.5e53 kg | at most 1e55 |
| ρP | c⁵/(ħG²) from CODATA 2022: 5.1548e96 kg/m³ | at least 5.1e96 |

The horizon count at Planck 2018's Λ: 3π/(Λ lp²) = 3.31e122 nats, 4.77e122 bits. Egan & Lineweaver give 2.6e122 k for
today's event horizon, which is smaller than √(3/Λ), the horizon it tends to. DESI DR2 (2025) prefers dark energy that
changes over time at 2.8–4.2σ, which bears on B1 (a constant Λ).
