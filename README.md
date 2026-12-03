# IRL formal proofs: Tetelestai's mathematics

The proofs behind the security bounds of Tetelestai, the part of [IRL](https://irl.ing) that rests on counting rather
than on any problem being hard: a one-time message authentication code (Wegman and Carter) and recovery shares
(Shamir's scheme with an AMD tamper check). The bounds are counts, so they hold whatever P vs NP turns out to be, and
against a quantum computer. The reading behind them, and every link in the chain that isn't a count, are in the post
[Finished and numbered](https://irl.ing/blog/finished-and-numbered/) and its
[paper](https://irl.ing/papers/finished-and-numbered.pdf).

This repository is here so that someone who didn't write the proofs can read them, replay them, and say whether the
statements say what we claim. None of the mathematics is new.

## What's here

- **`lean/`**: Lean 4.35.0, no Mathlib. The root-count and forgery bounds, the one-time pad's count, the end-to-end MAC
  bound for byte messages, GF(2^128) as a field (GCM's polynomial irreducible, by Ben-Or's test and Fermat's little
  theorem), the AMD tamper bound (like the MAC's, down to GF(2^128) as the code computes it), Shamir's threshold secrecy, two curvature theorems on trees, the quoting IRL's
  moderation prompts use (no input can spell a tag or a model's control token; from Phrack 73), and the galactic budget
  (a quoted 2^1000-operation claim's arithmetic checked, and the MAC's forgery bound shown to hold for any amount of
  computing, for coin-tossing attackers and on real byte messages: `lean/Irl/Galactic.lean`), every try in a side's
  life counted together (`lean/Irl/Tries.lean`), and the same bounds for a key of one uniform source plus anything at all
  (`lean/Irl/Knightian.lean`), and not when the other source sees it first; the interactive forger reduced to its
  all-refusal path, and averaged over its coins when it tosses them, and the union bound with no independence (`lean/Irl/Interactive.lean`); honest tags of statements chosen as the forger likes, interleaved with its tries, with the same bound over the
  explicit joint space of keys and pads (`lean/Irl/Transcript.lean`); tries at positions the forger has seen and at positions the
  sender hasn't used yet, mixed with honest statements, with the same bound (`lean/Irl/Compose.lean`); and version 2 recovery
  sheets' scaled forgery, IRL-015 (`lean/Irl/AmdScale.lean`). The record of IRL's
  last run of all of it is `lean/results.json`, timestamped in Bitcoin with OpenTimestamps (`lean/results.json.ots`)
  and served at https://irl.ing/formal/lean.json. Of the 59,074 declarations the checkers replay, 1,150 are IRL's own
  (825 theorems, counting the lemmas Lean generates for them); the rest are Lean's core library.
  [`lean/README.md`](lean/README.md) replays it by hand.
- **`cosmos/`**: Lean 4.35.0 on Mathlib v4.35.0, apart from `lean/`. The horizon count (between 10^122 and 10^123
  nats), the contents' share of it (under 10^-17), the mass at the Planck density (inside a ball of radius 10^-14 m),
  a capacity count (no encoding stores more messages than there are states), no still universe without a balanced
  cosmological constant, and one moment fixing a reversible history. Physics enters only as the fields of one
  structure of measured values, each checked against its source. [`cosmos/README.md`](cosmos/README.md),
  [`cosmos/AUDIT.md`](cosmos/AUDIT.md), and the post that explains it, [`cosmos/ARTICLE.md`](cosmos/ARTICLE.md).
- **`targets/`**: IRL's fourteen numbered open problems as Lean statements (`Targets.lean`), the solutions to all of
  them (`Solutions/`), and nineteen guards on the statements (`Guards.lean`): a witness that a statement's
  hypotheses can be met, or a near miss shown false. IRL-008 to IRL-011 (a closed form for curvature on trees, and three
  statements about the one-time key book) were read a second time on 29 November 2026 and judged by IRL's gate on
  30 November: none was found wrong, and one case outside IRL-010's model (a tag checked across two pads) is now
  refused by the code. For those four, a reader who hadn't seen the register's statements wrote each again from the
  words and the code (`Audit/`), and each is proved from its solution (`AuditProofs/`). IRL-012 (recovery passes over a
  changed share), IRL-013 (a key book open in many tabs never sends a byte twice, with one tab at a time and the
  record saved durably before a statement leaves) and IRL-014 (trust is conserved: a group of accounts ends with at
  most the trust that crossed into it, the bound IRL's bot defence rests on) were read a second time on 1 December 2026
  by an AI-assisted reading from outside this work and judged by IRL's gate that day: each reads true with
  corrections, all at the edges between a statement, its words and the code, none in the mathematics. The corrections
  are in IRL's register; the four theorems the reading asked for are in the solutions (`any_wrong_passes`,
  `sent_saved`, `conserved`, `count_normalized`).
- **`spark/`**: the one-time MAC and the AMD check written again in SPARK and proved free of run-time errors, with
  their contracts, by GNATprove. IRL runs them beside its JavaScript on the same inputs. [`spark/README.md`](spark/README.md).
- **`verify.mjs`**: checks every theorem's axioms, has Lean's comparator judge the solutions and guards in a sandbox
  (and refuse three planted fakes), and checks the audit's proofs. **`.github/workflows/check.yml`** runs everything on
  every push.

## How to check it

Linux x86-64. Get Lean 4.35.0 and check its SHA-256 (`lean/README.md`, step 1), put its `bin` directory on `PATH`, and
install bubblewrap. Then:

```
cd lean && lake build && cd ..
node verify.mjs axioms
node verify.mjs judge
node verify.mjs audit
```

`cosmos/README.md` has its own steps: it fetches Mathlib first.

`lean/README.md` also replays the build through six more checker runs: Lean's kernel twice more (once in its
paranoid mode), and four separate implementations of it (con-leche, con-ron, nanoda, lean4lean).

## What a pass means, and what it doesn't

A pass means the proofs prove the statements as written, on Lean's three standard axioms at most. It doesn't mean the
statements say what we claim: checkers accept a valid proof of a statement that misses the point just as readily.
`lean/AUDIT.md` quotes every statement and reads it against its claim. **It has been read twice**: by the same work
that wrote the proofs, and on 1 December 2026 by an AI-assisted reading from outside that work, which found no fault in
the mathematics and thirteen places where a claim said more than its statement, since corrected (each correction is
under its theorem). Readings by IRL's founder and by a person outside are still open. A person's outside reading is the step that
matters most, and the reason this repository is public.

The proofs are about Lean's model of IRL's code, not the code. That the JavaScript computes the model rests on tests:
sixteen vectors from the code, which the kernel recomputes, and the SPARK programs agreeing with it on every input
IRL's runs try. Timing isn't covered by any proof here. IRL's JavaScript MAC used to multiply with BigInt, whose time
depends on the key, which matters for version 2 key books (one hash key for a book's life); it now uses the same
masked, 128-step design as the SPARK code, with a test that times it, though JavaScript can't guarantee constant time
the way compiled code can. Randomness, keys and pads used once, and how keys are carried and held are
physics and procedure: no proof here covers them.

## Pointers into IRL's own repository

Comments name files in IRL's own repository (`src/`, `scripts/`, `docs/`, `tests/`), which isn't public. They say where
each statement comes from. The record's `commit` is a commit there. These files are IRL's, unchanged, except paths in
the READMEs and the audit, and two comment lines in `lean/Irl/CurvatureTrees.lean`; no declaration differs. IRL's
other formal work stays private.

## Writing to us

If you find a statement that doesn't say what its claim says, a proof that shouldn't pass, or a mistake in the
reading, open an issue or write to hello@irl.ing.

## Credits and licence

The reading and the questions are IRL's founder's. The mathematics is older than IRL: C. E. Shannon (1949), Adi Shamir
(1979), Michael O. Rabin (1980), Michael Ben-Or (1981), Mark N. Wegman and J. Lawrence Carter (1981), and Ronald Cramer,
Yevgeniy Dodis, Serge Fehr, Carles Padró and Daniel Wichs (2008). The method owes much to Alexander S. Donahue's
archive and repositories; part of `lean/Irl/Field.lean` is adapted from his secmesh-pqsi (see `NOTICE`). The judge is
Lean's comparator; the practice of judging a solution against a trusted copy of its statement is
bigospeedrun/verifier's. The proofs and models were written with AI coding assistance; the checkers above check the
proofs, and what the statements mean is what the audit is for. None of the people or projects named here has reviewed
or endorsed this work.

Apache License 2.0: [`LICENSE`](LICENSE), [`NOTICE`](NOTICE).
