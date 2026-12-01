# IRL's Lean proofs, replayed by hand

These are the proofs behind the bounds in Tetelestai's one-time MAC and recovery shares, the curvature theorem
and the GCM field fact (`docs/formal.md`, sections 17 to 19). Lean 4.35.0, no Mathlib. You need no npm and no
account: only the release below and these steps. In IRL's own repository `npm run lean` does the same thing; here
`node verify.mjs axioms` and `.github/workflows/check.yml` do.

## 1. Get the exact toolchain

- URL: `https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst`
- SHA-256: `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`

```
curl -L -o lean.tar.zst <URL>
sha256sum lean.tar.zst            # must print the SHA-256 above
mkdir -p ~/.lean4 && tar --zstd -xf lean.tar.zst -C ~/.lean4
export PATH=~/.lean4/lean-4.35.0-linux/bin:$PATH
lean --version                    # Lean (version 4.35.0, x86_64-unknown-linux-gnu, ...)
```

The release bundles `lake` and every checker used below. Linux x86-64 only.

## 2. Build: Lean's own kernel checks every proof

```
cd lean
lake build
```

A pass is a build with no error. A `sorry` or a failed step stops it.

## 3. Each theorem's axioms

```
lake env lean Check.lean
```

It prints one line per theorem: `'Irl.name' does not depend on any axioms` or
`'Irl.name' depends on axioms: [propext, Classical.choice, Quot.sound]`. A pass is no axiom outside those three.
`sorryAx` would mean an unproved hole. `amdTag_spec` uses none.

## 4. Export, then replay in other checkers

```
mkdir -p .lake
LEAN_PATH=.lake/build/lib/lean leanexport Irl > .lake/export.ndjson
```

The file is large (the script's own comment says about 350 MB; keep 1.5 GB free). Then, from `lean`:

```
lake env leanchecker Irl
lake env leanchecker-paranoid Irl
con-leche --verified .lake/export.ndjson
con-ron   --verified .lake/export.ndjson
nanoda_bin nanoda.json
LEAN_ABORT_ON_PANIC=1 lean4lean --import .lake/export.ndjson
```

`nanoda.json` is exactly what the script writes (use the absolute path of the export file):

```json
{"export_file_path":"/abs/path/lean/.lake/export.ndjson","use_stdin":false,
 "permitted_axioms":["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error":false,"nat_extension":true,"string_extension":true}
```

(The prelude declares `sorryAx`; with `unpermitted_axiom_hard_error` false, nanoda errors only if a proof uses it.)
A pass is exit status 0 from each command. `con-leche` and `con-ron` print `accepted N declarations`.
`leanchecker` and `leanchecker-paranoid` are Lean's kernel run again outside `lake build`. `con-leche`, `con-ron`,
`nanoda` and `lean4lean` are separate implementations; `lean4lean` prints `checked N declarations`. It refuses the
oleans ("incompatible header") but reads the export, which is how Lean's comparator runs it.

## 5. The open-problem register, judged

From the repository root, with bubblewrap installed (`sudo apt-get install bubblewrap`):

```
node verify.mjs judge
node verify.mjs audit
```

It has Lean's comparator judge every solution (`verify.mjs`, IRL's `scripts/lean-judge.mjs` with its paths changed): a project assembled in a temporary directory, a challenge restating each
problem's `Target` with `sorry`, and `lake comparator --paranoid` in the sandbox. A pass ends with "Your solution is
okay!" and six kernels accepting: Lean's own, its paranoid mode, lean4lean, nanoda, con-leche and con-ron. The
same run judges the guards in `targets/Guards.lean`, then plants three bad solutions (a different statement, an
added axiom, a declaration added with Lean's kernel switched off) and checks the judge refuses each, and records which
environment variables a solution's build can see. Everything compiles with `autoImplicit` off (`lakefile.toml`).
`node verify.mjs audit` then checks the audit: IRL-008 to IRL-011 written again by a reader who hadn't seen the
register's statements (`targets/Audit/`), each proved from its solution (`targets/AuditProofs/`), on Lean's standard
axioms at most.

## What the theorems say

- `Irl.poly_root_bound`: over any field, a nonzero polynomial of degree at most d has at most d distinct roots
  (adapted from secmesh-pqsi, Apache-2.0).
- `Irl.amdTag_spec`: the Lean `amdTag` is the formula `shares.js` computes, t = x^(d+2) + s_1 x + ... + s_d x^d.
- `Irl.amd_offset_root_bound`: in characteristic 2 with d odd, a nonzero offset passes the recovery-share check
  for at most d + 1 values of x (F6.5's (d+1)/2^128).
- `Irl.hornerFold_eq_macHash`: `mac.js`'s loop, h = (h + b)·k per block, computes k times the reversed blocks
  read as a polynomial.
- `Irl.mac_offset_root_bound`: a forgery offset fits at most max(L, L') keys (F6.3's L/2^128).
- `Irl.costE_le`, `Irl.costF_le`: every feasible transport plan costs at least the closed form (dual bounds).
- `Irl.curved_ads_gauss_bonnet_subcritical`: on the (p+1)-regular tree, re-weighting one edge to w <= p leaves
  the summed curvature deficit at 0.
- `Irl.curved_ads_supercritical_pinch_deficit`: for w > p the sum is -2(w - p)/(w + p).
- `Irl.pinch_deficit_neg`: that deficit is a loss.
- `Irl.curved_ads_gauss_bonnet`: both regimes in one statement, for a branching number p >= 2. (The name is the
  source sheet's; its author withdrew the "Gauss–Bonnet" label on 27 November 2026.
  The statement is a curvature sum, not the topological theorem.)
- `Irl.gcm_poly_irreducible_test`: Rabin's test passes for x^128 + x^7 + x^2 + x + 1, computed by the kernel
  (`decide +kernel`, no `native_decide`).
- `Irl.gcm_poly_irreducible`: x^128 + x^7 + x^2 + x + 1 is irreducible, by Ben-Or's test (`Irl.gcm_benor_test`, 64 gcds
  computed by the kernel) and Fermat's little theorem in GF(2)[x]/g (`Irl.fermat`, `Irl.x_pow_two_pow_dvd`);
  `Irl.mac_pad_security_gcm` is the MAC's bound for byte messages over that field, nothing assumed about it.

## What this doesn't prove

- The probability step: dividing a root count by 2^128 needs x or k uniform, which is the system's randomness.
- That `shares.js`, `mac.js` and `field.js` compute what the Lean definitions say. SPARK proofs and tests cover
  that (`docs/formal.md`, sections 12 to 16).
- The infinite tree as an object, the holographic reading of the curvature formula, and anything about real
  friendship graphs.
- Rabin's criterion itself: it is cited (Rabin 1980, Theorem 8), not formalized. The irreducibility it was cited for
  is proved another way (`Irl.gcm_poly_irreducible`).
- That the statements say what we mean. Checkers confirm the proofs prove the statements as written. Reading
  the statements is a person's job.
