# Statement fidelity: what each Lean theorem says, read against what we claim

A proof assistant proves what was written, not what was meant. The kernel runs, the checkers replay, and none of
them can tell whether `mac_offset_root_bound` is about mac.js. That is a reading, and this file is the reading:
for every theorem `npm run lean` gates (`scripts/lean.mjs`, `lean/results.json`), its statement verbatim,
the claim it carries in the ledger (`docs/claims.md`), what it says in plain words, and what it does not say.
`tests/lean-record.test.js` holds the quoted statements to the source files word for word, so this file cannot
drift from the proofs; the readings are a person's, and they are dated and signed.

The practice is Alexander S. Donahue's archive's statement-fidelity audit (November 2026), read from his result
sheet and adopted. Cycle 1 below was written by the session that wrote the proofs — the least independent reader
there is. Cycle 2 is the owner's, cycle 3 a stranger's.

Readings: cycle 1 — the proofs' own session, 27 November 2026. Cycle 2 — the owner: pending. Cycle 3 — outside:
1 December 2026, an AI-assisted reading from outside this work, which the owner commissioned, of the 60 statements,
the definitions they rest on, the ledger rows they cite and the code they model (with the public irl-formal for
definitions the packet left out), given without cycle 1's reading so as not to steer it. It didn't replay the proofs.
47 read true, 12 true with corrections, and one claim line said more than its statement (`gcm_poly_irreducible_test`,
corrected below); no mathematical fault. Each correction is under its theorem ("Outside reading") and in the ledger; the
further theorem it asked for, the AMD chain over the code's own field, is built (`gf128_char2`, `amdTag_val`,
`amdPasses_val`, `amd_tamper_security_field`, `amd_tamper_security_gcm`). The same reader then read the corrections
(1 December 2026, the nine theorems added since with their definitions, the corrected notes and ledger rows, and the
code changed): all nine read true, `any_wrong_passes` with its comment narrowed to checks that only refuse or choose
among the groups that passed; no overcorrection; still to say more exactly, and now said, in the ledger (C2, C4, C14,
C16, C18, C25, C30) and the register (IRL-012 to 014): the independence and sampling conditions, that recovery without
an untouched group isn't sure to refuse, and that the trust bound is per unit of trust crossing in, not per
friendship. And it read those corrections (1 December 2026, the fourth reading that day): no statement withdrawn. It
asked whether a recovery share whose point was changed still fits the fixed-offset model of `amd_offset_root_bound`
and IRL-012. It doesn't. The statements are about offsets and are true; what the ledger and the register said they
covered was wider than that, and working it out found two forgeries in `recoverReport`, neither a fault in a theorem
(C4 and IRL-012 now say what is covered, what was closed and what is open). It also asked for the count in the
recovery bound to be fixed before any group is checked, for Shamir's coefficients to be jointly uniform across the
bytes, and for `quoted_injective` to be read over well-formed strings, since the code now makes them so first.

## Irl/Field.lean

### `Irl.poly_root_bound`

```lean
theorem poly_root_bound :
    ∀ (d : Nat) (p : List F) (roots : List F),
      p.length ≤ d + 1 →
      PolyNonzero p →
      PairwiseNeq roots →
      (∀ r ∈ roots, evalPoly p r = 0) →
      roots.length ≤ d := by
```

- **Claim:** C1, a nonzero polynomial of degree at most d has at most d roots, over any field.
- **Reads as:** `p` is a coefficient list, lowest power first, of length at most d + 1 (so degree at most d);
  `PolyNonzero p` says some coefficient isn't 0; `roots` is any duplicate-free list of field elements at which
  `evalPoly p` is 0; then `roots` has at most d entries. `F` is any type with the `SimpleField` axioms.
- **Does not say:** anything about GF(2^128) in particular; that `evalPoly` is how the code evaluates anything
  (it is the mathematician's Horner form, and the MAC theorem below connects it to mac.js's loop).
- **Rests on:** `SimpleField` (eleven axioms, Field.lean), `evalPoly`, `PolyNonzero`, `PairwiseNeq`.

## Irl/Amd.lean

### `Irl.amdTag_spec`

```lean
theorem amdTag_spec (s : List F) (x : F) :
    amdTag s x = x * evalPoly s x + powF x (s.length + 2) := by
```

- **Claim:** C4 (part): the Lean tag is the formula shares.js computes, t = x^(d+2) + s_1·x + … + s_d·x^d.
- **Reads as:** `amdTag s x`, defined as a polynomial evaluation, equals x·(s_1 + s_2·x + … + s_d·x^(d−1)) plus
  x^(d+2): exactly s_1·x + … + s_d·x^d + x^(d+2).
- **Does not say:** that shares.js computes this (section 15's SPARK proof and the AMD vectors in Irl/Vectors.lean,
  checked by the kernel against shares.js's own tags, carry that).
- **Rests on:** `amdTag`, `evalPoly`, `powF`.

### `Irl.amd_offset_root_bound`

```lean
theorem amd_offset_root_bound
    (char2 : ∀ b : F, b + b = 0)
    (d : Nat) (hodd : d % 2 = 1)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (a c : F)
    (hoff : ¬(s' = s ∧ a = 0 ∧ c = 0))
    (xs : List F) (hpw : PairwiseNeq xs)
    (hpass : ∀ x ∈ xs, amdTag s' (x + a) = amdTag s x + c) :
    xs.length ≤ d + 1 := by
```

- **Claim:** C4: a tampering offset by anyone who doesn't know x passes for at most d + 1 values of x.
- **Reads as:** in a field of characteristic 2, with d odd, for a share of d blocks, any change to the blocks
  (s → s'), the x part (x → x + a) or the tag (t → t + c) other than no change at all: the set of x at which the
  changed share still checks (the changed tag equals the tag of the changed blocks at the changed x) has at most
  d + 1 members.
- **Does not say:** that x is uniform or secret (that is the probability theorem's hypothesis and the key book's
  job); that the attacker's offset is independent of x — the statement quantifies over fixed (s', a, c), which is
  the model of an attacker who doesn't know x; anything for even d (`blocksFor` in shares.js makes d odd, and the
  proof needs it: with the hypothesis removed the build fails).
- **Outside reading (1 December 2026):** true with a correction. The offset must be fixed independently of x, not only chosen by someone who doesn't know all of x: partial knowledge of x could be enough to aim it. The statement fixes s, s′, a and c before counting x, which is that model; C4 now says so.
- **Rests on:** `amdTag`, `PairwiseNeq`, `char2` as a hypothesis (true in GF(2^128): a + a = 0).

## Irl/Mac.lean

### `Irl.hornerFold_eq_macHash`

```lean
theorem hornerFold_eq_macHash (k : F) (bs : List F) : hornerFold k 0 bs = macHash bs k := by
```

- **Claim:** C3: mac.js's loop computes the polynomial the bound is about.
- **Reads as:** folding h = (h + b)·k over the blocks from h = 0 gives k times the reversed block list read as a
  polynomial at k: b_1·k^L + … + b_L·k.
- **Does not say:** that mac.js runs this loop — by reading, it does (`for (const b of blocksOf(message, gf)) h =
  gf.mul(gf.add(h, b), k)`), and the MAC vectors in Irl/Vectors.lean check the concrete loop `macTagMod` against
  mac.js's own tags; the generic `hornerFold` and the concrete `macTagMod` have the same shape, but the identity
  between them would need GF(2^128) built as a `SimpleField` instance in Lean, which is not done.
- **Rests on:** `hornerFold`, `macHash`, `evalPoly`.

### `Irl.mac_offset_root_bound`

```lean
theorem mac_offset_root_bound
    (bs bs' : List F) (Δ : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ Δ ≠ 0)
    (ks : List F) (hpw : PairwiseNeq ks)
    (hpass : ∀ k ∈ ks, hornerFold k 0 bs' = hornerFold k 0 bs + Δ) :
    ks.length ≤ max bs.length bs'.length := by
```

- **Claim:** C2: a forger shown one (message, tag) fits another message only on at most max(L, L′) keys.
- **Reads as:** for two block lists and a tag offset Δ, if the lists differ at equal length, or their last blocks
  differ, or Δ ≠ 0, then the set of keys k at which the second list's hash equals the first's plus Δ has at most
  max(L, L′) members.
- **Does not say:** why two different messages always satisfy `hdiff` — that is mac.js's encoding (the last block
  is the length block, so different byte lengths give different last blocks, and equal lengths give equal block
  counts with a differing block), carried as the hypothesis and checked by `tests/tetelestai.test.js`; anything
  about the pad r, which cancels in the difference and is why the tag offset is what the forger chooses; that the
  key is uniform or used once.
- **Outside reading (1 December 2026):** true with corrections. The hypothesis keeps the difference polynomial nonzero; it is not "the block lists differ", since lists that differ only by leading zero blocks are one polynomial (Blocks.lean's length block rules that out for byte messages). And the bound is max(L, L′)/2^128, which "L/2^128" in the ledger and the code's comments shortened; both now say which L.
- **Rests on:** `hornerFold`, `coeff`, `PairwiseNeq`.

## Irl/Curvature.lean

### `Irl.costE_le`

```lean
theorem costE_le (w p : Rat) (π : PlanE) (h : π.Feasible w p) : costE w p ≤ π.cost w := by
```

- **Claim:** C20 (part): the transport cost across the re-weighted edge is certified from below.
- **Reads as:** every plan by class (v→u, v→far, u's others→u, others→far) with nonnegative masses and the four
  marginals costs at least the closed form `costE`, in units where masses are scaled by (w + p) and lengths by w.
- **Does not say:** that class-level plans see every vertex-level plan (tests/curvature.test.js's full flow agrees
  on 360 cases; the reduction is argued, not proved); anything for w or p outside the feasibility of the plan.
- **Rests on:** `PlanE`, `PlanE.Feasible`, `PlanE.cost`, `costE`.

### `Irl.costF_le`

```lean
theorem costF_le (w p : Rat) (hw : 0 ≤ w) (π : PlanF) (h : π.Feasible w p) : costF w p ≤ π.cost w := by
```

- **Claim:** C20 (part): the same for each of the 2p edges beside the re-weighted one.
- **Reads as:** every feasible six-class plan costs at least `costF`; the surplus is 2w times the mass u₁ sends
  back to u.
- **Does not say:** the class reduction, as above; it needs w ≥ 0.
- **Rests on:** `PlanF`, `PlanF.Feasible`, `PlanF.cost`, `costF`.

### `Irl.curved_ads_gauss_bonnet_subcritical`

```lean
theorem curved_ads_gauss_bonnet_subcritical (w p : Rat) (hw : 0 < w) (hp : 2 ≤ p) (h : w ≤ p) :
    integrated w p = 0 := by
```

- **Claim:** C20: for every stretch and subcritical pinch, the tree's integrated curvature is unchanged.
- **Reads as:** `integrated w p` is (κ_e − κ_AdS) + 2p·(κ_f − κ_AdS), the change over the one re-weighted edge and
  the 2p edges at its ends; for 0 < w ≤ p and p ≥ 2 it is exactly 0.
- **Does not say:** that edges further out are unchanged (that is locality: argued in docs/formal.md and checked
  exactly on balls by the test, not stated in Lean); that p is a whole number (the Rat form takes any p ≥ 2; the
  Nat form below is the tree's).
- **Outside reading (1 December 2026):** true with a correction. `integrated` already chooses which edges change (the re-weighted edge and its 2p neighbours); that every other edge of the infinite tree is unchanged is argued, not proved here. The minima rest on `costE_le` and `costF_le` together with `costE_achieved` and `costF_achieved` in the source. A curvature identity on a tree is not a bot detector's accuracy.
- **Rests on:** `integrated`, `kappaE`, `kappaF`, `kappaAdS`, `costE`, `costF`.

### `Irl.curved_ads_supercritical_pinch_deficit`

```lean
theorem curved_ads_supercritical_pinch_deficit (w p : Rat) (hw : 0 < w) (hp : 2 ≤ p) (h : p < w) :
    integrated w p = -2 * (w - p) / (w + p) := by
```

- **Claim:** C20: past the critical weight the tree loses exactly 2(w − p)/(w + p).
- **Reads as:** for w > p the same integrated change equals −2(w − p)/(w + p). With w = e^(−σ) this is the sheet's
  −2(e^(−σ) − p)/(e^(−σ) + p).
- **Does not say:** anything about the holographic reading of the formula; see the subcritical note on locality.
- **Outside reading (1 December 2026):** true with a correction: the same boundary as the subcritical case (the edges `integrated` counts are chosen by its definition; locality on the infinite tree is argued).
- **Rests on:** as above.

### `Irl.pinch_deficit_neg`

```lean
theorem pinch_deficit_neg (w p : Rat) (hw : 0 < w) (hp : 2 ≤ p) (h : p < w) : integrated w p < 0 := by
```

- **Claim:** C20 (part): the deficit is a loss.
- **Reads as:** for w > p the integrated change is strictly negative.
- **Does not say:** how large; the formula above does.

### `Irl.curved_ads_gauss_bonnet`

```lean
theorem curved_ads_gauss_bonnet (w : Rat) (p : Nat) (hw : 0 < w) (hp : 2 ≤ p) :
    integrated w p = if w ≤ (p : Rat) then 0 else -2 * (w - p) / (w + p) := by
```

- **Claim:** C20: both regimes in one line, for a branching number p ≥ 2 as a natural number.
- **Reads as:** the two theorems above, with p the tree's actual p.
- **Does not say:** more than they do.
- **Outside reading (1 December 2026):** true with a correction: the same boundary as its two regimes.

## Irl/Gcm.lean

### `Irl.gcm_poly_irreducible_test`

```lean
theorem gcm_poly_irreducible_test : rabin128 gcmPoly = true := by
```

- **Claim:** a record toward C17, not C17 itself: Rabin's test computed for GCM's polynomial, its criterion cited. C17's irreducibility is `gcm_poly_irreducible` (Irl/BenOr.lean).
- **Reads as:** the kernel computed `rabin128 gcmPoly` — x^(2^128) ≡ x and gcd(f, x^(2^64) + x) = 1 over GF(2),
  on bit-polynomials — and it came out `true`.
- **Does not say:** that passing Rabin's test makes a polynomial irreducible. That is Rabin's criterion (Rabin
  1980, Theorem 8), cited and not formalized here. The irreducibility itself is proved another way, by Ben-Or's test
  (Irl/BenOr.lean, `gcm_poly_irreducible`), so C17 is `lean`; this computation stays as the record of Rabin's test. It also rests on
  `gcmPoly` being the polynomial field.js reduces by (bit 128, then 135): the MAC and AMD vectors in
  Irl/Vectors.lean, computed by field.js and recomputed by `mulmod gcmPoly`, are the check that it is.
- **Outside reading (1 December 2026):** its claim line said more than its statement: it records that a computation came out true, not Rabin's criterion. The claim line above is corrected; C17's irreducibility is `gcm_poly_irreducible` (Irl/BenOr.lean).
- **Rests on:** `rabin128`, `frob`, `pgcd`, `pmod`, `mulmod`, `gcmPoly`; the kernel's and each checker's
  big-number arithmetic (the Nat extensions), which is part of the trusted base for this theorem alone.

## Irl/Probability.lean

### `Irl.mac_forgery_probability`

```lean
theorem mac_forgery_probability
    (keys : List F) (hpw : PairwiseNeq keys) (hn : 0 < keys.length)
    (bs bs' : List F) (Δ : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ Δ ≠ 0) :
    macForgeryProbability keys bs bs' Δ ≤ ((max bs.length bs'.length : Nat) : Rat) / (keys.length : Rat) := by
```

- **Claim:** C2: F6.3 as a probability, max(L, L′)/|keys| for a key drawn uniformly from any duplicate-free key
  space.
- **Reads as:** `macForgeryProbability` is the number of keys in `keys` at which the forgery fits, divided by the
  number of keys; it is at most max(L, L′) over the number of keys.
- **Does not say:** that the key is uniform — "the fraction of keys that fit" *is* the probability only under a
  uniform draw, and that is the key book's randomness, outside Lean (C18 stays `paper`); that `keys` is the whole
  field (the `_gf128` form fixes its size at 2^128 but still takes the list as given).
- **Rests on:** `macForgeryProbability`, `macFits` (a decidable equality of hashes), `mac_offset_root_bound`.

### `Irl.mac_forgery_probability_gf128`

```lean
theorem mac_forgery_probability_gf128
    (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (bs bs' : List F) (Δ : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ Δ ≠ 0) :
    macForgeryProbability keys bs bs' Δ ≤ ((max bs.length bs'.length : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** C2: the same with 2^128 keys: max(L, L′)/2^128, the number F6.3 quotes.
- **Reads as / does not say:** as above, with the key space's size fixed.

### `Irl.amd_tamper_probability`

```lean
theorem amd_tamper_probability
    (char2 : ∀ b : F, b + b = 0)
    (d : Nat) (hodd : d % 2 = 1)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (a c : F) (hoff : ¬(s' = s ∧ a = 0 ∧ c = 0))
    (xs : List F) (hpw : PairwiseNeq xs) (hn : 0 < xs.length) :
    amdTamperProbability xs s s' a c ≤ ((d + 1 : Nat) : Rat) / (xs.length : Rat) := by
```

- **Claim:** C4: F6.5 as a probability, (d + 1)/|xs| for x drawn uniformly from any duplicate-free space.
- **Reads as:** the fraction of x in `xs` at which the tampered share passes is at most (d + 1) over the number
  of x.
- **Does not say:** uniformity, as above; anything the root bound doesn't.
- **Rests on:** `amdTamperProbability`, `amdPasses`, `amd_offset_root_bound`.

### `Irl.amd_tamper_probability_gf128`

```lean
theorem amd_tamper_probability_gf128
    (char2 : ∀ b : F, b + b = 0)
    (d : Nat) (hodd : d % 2 = 1)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (a c : F) (hoff : ¬(s' = s ∧ a = 0 ∧ c = 0))
    (xs : List F) (hpw : PairwiseNeq xs) (hsize : xs.length = 2 ^ 128) :
    amdTamperProbability xs s s' a c ≤ ((d + 1 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** C4: (d + 1)/2^128, the number F6.5 quotes.
- **Reads as / does not say:** as above, with the space's size fixed.

## Irl/Shamir.lean
### `Irl.shamir_interpolation`

```lean
theorem shamir_interpolation (pts : List (F × F)) (hpw : PairwiseNeq (pts.map Prod.fst)) :
    ∃ p : List F, p.length ≤ pts.length ∧ ∀ q ∈ pts, evalPoly p q.1 = q.2 := by
```

- **Claim:** C14, the existence half: through any points at distinct x there is a polynomial of degree below their
  number.
- **Reads as:** `pts` is any list of pairs (x, y) whose x's (`pts.map Prod.fst`) are pairwise distinct; there is a
  coefficient list `p`, lowest power first, of length at most `pts.length` (so degree below the number of points) with
  `evalPoly p x = y` for every pair. The witness is Newton's construction (`newton`): the points added one at a time,
  each correction a multiple of the nodal polynomial Π (X − x) of the points already fitted, which is 0 at all of
  them and not 0 at the new x.
- **Does not say:** that the polynomial is unique (`shamir_uniqueness`); anything about how its coefficients are
  drawn; that shamir-secret-sharing's code builds it this way (ledger C15).
- **Rests on:** `nodal`, `newton`, `newton_spec`, the polynomial helpers of Irl/Amd.lean (`mulLinear`, `polyAdd`,
  `polyScale` and their evaluation and length lemmas), `SimpleField`.

### `Irl.shamir_uniqueness`

```lean
theorem shamir_uniqueness (k : Nat) (pts : List (F × F)) (hpw : PairwiseNeq (pts.map Prod.fst)) (hk : pts.length = k)
    (p q : List F) (hp : p.length ≤ k) (hq : q.length ≤ k)
    (hpfit : ∀ r ∈ pts, evalPoly p r.1 = r.2) (hqfit : ∀ r ∈ pts, evalPoly q r.1 = r.2) :
    ∀ i, coeff p i = coeff q i := by
```

- **Claim:** C14, the uniqueness half: two polynomials of degree below k through the same k points are the same
  polynomial.
- **Reads as:** `pts` holds exactly k points (`hk`) at pairwise distinct x's; `p` and `q` are coefficient lists of
  length at most k, both fitting every point; then every coefficient agrees, `coeff p i = coeff q i` for all i
  (`coeff` reads 0 past a list's end, so lists of different lengths that differ only by trailing zeros count as the
  same polynomial, as they should).
- **Does not say:** `p = q` as lists (a trailing 0 may be present in one and not the other); anything when fewer than k
  points are given, which is exactly the room `shamir_secrecy` uses.
- **Rests on:** `poly_root_bound` (the difference `polySub p q` has degree below k and k roots, so it is the zero
  polynomial), `polySub` with its `_eval`, `_coeff` and `_length` lemmas, `coeff_zero_of_not_nonzero`,
  `sf_eq_of_add_neg`.

### `Irl.shamir_secrecy`

```lean
theorem shamir_secrecy (k : Nat) (shares : List (F × F)) (hk : shares.length + 1 = k)
    (hpw : PairwiseNeq (shares.map Prod.fst)) (hnz : ∀ r ∈ shares, r.1 ≠ 0) (s : F) :
    ∃ p : List F, p.length ≤ k ∧ evalPoly p 0 = s ∧ (∀ r ∈ shares, evalPoly p r.1 = r.2) ∧
      ∀ p' : List F, p'.length ≤ k → evalPoly p' 0 = s → (∀ r ∈ shares, evalPoly p' r.1 = r.2) →
        ∀ i, coeff p' i = coeff p i := by
```

- **Claim:** C14, fewer than k shares say nothing about the secret (F6.4).
- **Reads as:** `shares` is a list of k − 1 pairs (`hk`: one fewer than the threshold) at pairwise distinct x's, none of
  them 0 (`hnz`; 0 is where the secret sits). For every candidate secret `s` there is a coefficient list `p` of length
  at most k with `evalPoly p 0 = s` that fits every share, and any `p'` of length at most k with `p'(0) = s` fitting
  every share has the same coefficients as `p`. So the k − 1 shares are consistent with every secret, by exactly one
  polynomial each: the map from the dealer's k − 1 free coefficients to the shares is a bijection for each secret,
  and the shares alone cannot tell one secret from another.
- **Does not say:** that the dealer's coefficients are drawn uniformly, which is what turns "one polynomial per secret"
  into "the same distribution of shares for every secret" (ledger C18, `paper`; the key book, docs/tetelestai.md);
  that shamir-secret-sharing's code is this construction (C15, an audited library; it works in GF(2^8), one byte at a
  time, and this theorem holds in any field, GF(2^8) included); anything when two shares sit at one x or a share sits
  at x = 0 (excluded by hypothesis, and refused by the code).
- **Outside reading (1 December 2026):** true with corrections. It is stated for exactly k − 1 shares; a smaller set is a marginal of that case under the uniform draw, which isn't this statement. And every secret having one consistent polynomial is a count: it is "says nothing" only with the coefficients drawn uniformly and independently of the secret (C18). C14 now says so.
- **Rests on:** `newton_spec` (the point (0, s) prepended to the shares and fitted), `shamir_uniqueness`.

## Irl/Pad.lean

### `Irl.pad_exists`

```lean
theorem pad_exists (h t : F) : h + (t + -h) = t := by
```

- **Claim:** C24, the existence half: for any hash value h and any tag t there is a pad r with h + r = t.
- **Reads as:** in any `SimpleField`, the pad `t + -h` added to `h` gives `t`.
- **Does not say:** that it is the only such pad (`pad_unique`); anything about how the pad is chosen.
- **Rests on:** `SimpleField`'s additive axioms alone; the kernel reports no axioms at all under it.

### `Irl.pad_unique`

```lean
theorem pad_unique (h t r : F) (hr : h + r = t) : r = t + -h := by
```

- **Claim:** C24, the uniqueness half: no other pad gives that tag from that hash.
- **Reads as:** if `h + r = t` then `r` is `t + -h`, the pad of `pad_exists`. With it: shown a tag, every hash value is
  consistent with it, by exactly one pad each.
- **Does not say:** that the pad is uniform and used once, which is what makes the tag independent of the hash (C18;
  F6.2's test, `tests/tetelestai.test.js`); anything about what the hash is a hash of.
- **Rests on:** `SimpleField`'s additive axioms alone; no axioms reported.

### `Irl.pad_count`

```lean
theorem pad_count (n m c : Nat) (hm : m < 2 ^ n) (hc : c < 2 ^ n) :
    ((List.range (2 ^ n)).filter (fun k => decide (m ^^^ k = c))).length = 1 := by
```

- **Claim:** C24 on words: of the 2^n pads on n-bit words, exactly one takes a given word to a given word.
- **Reads as:** `m` and `c` are n-bit words (natural numbers below 2^n); among the 2^n words `k` in
  `List.range (2 ^ n)`, exactly one satisfies `m ^^^ k = c` (XOR), namely `m ^^^ c`. So every (word, padded word)
  pair is reached by exactly one pad: under a uniform pad the padded word says nothing about the word.
- **Does not say:** that the pad is uniform (C18); that XOR on words is GF(2^128)'s addition (it is, under the code's
  bit order, but that identification is read, not proved here: GF(2^128) is not a `SimpleField` instance in Lean);
  that mac.js XORs its pad onto the hash (the vectors, Irl/Vectors.lean, pin `macTagMod`, which does).
- **Rests on:** `filter_length_one` (a duplicate-free list filtered by a test exactly one member passes has length 1),
  `List.nodup_range`, `Nat.xor_lt_two_pow`, `Nat.xor_assoc`, `Nat.xor_self`, `Nat.zero_xor`.

## Irl/Blocks.lean
### `Irl.blocksOf_injective`

```lean
theorem blocksOf_injective (m m' : List Nat) (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256)
    (hl : m.length < 2 ^ 128) (hl' : m'.length < 2 ^ 128) (h : blocksOf m = blocksOf m') : m = m' := by
```

- **Claim:** C19, two different messages never share a block sequence.
- **Reads as:** `m` and `m'` are messages as lists of bytes (natural numbers below 256), each shorter than 2^128 bytes;
  `blocksOf` is mac.js's splitting written in Lean — 16-byte blocks read big-endian (`beNat`, as field.js's fromBytes
  reads a block), the last zero-padded at the end (`padBlock`), then the length in bytes as the last block — and equal
  block lists mean equal messages. Blocks are natural numbers here, not field elements.
- **Does not say:** that this `blocksOf` is mac.js's: the vectors (Irl/Vectors.lean) pin it by bytes, each message
  split by the kernel and its tag recomputed; anything for messages of 2^128 bytes or more, where the length block
  would wrap (no message is that long); anything about the blocks as elements of GF(2^128), which is the join not built
  (section 20).
- **Rests on:** `beNat_inj` (big-endian reading is injective on bytes of equal count, by the division and remainder
  by 256^n), `padBlock_inj`, `blocks16Go_inj` (induction on the fuel, the message's length), `List.getLast?_concat`.

### `Irl.blocks_differ`

```lean
theorem blocks_differ (m m' : List Nat) (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256)
    (hl : m.length < 2 ^ 128) (hl' : m'.length < 2 ^ 128) (hne : m ≠ m') :
    ((blocksOf m).length = (blocksOf m').length ∧ blocksOf m ≠ blocksOf m') ∨
      (blocksOf m').getLast? ≠ (blocksOf m).getLast? := by
```

- **Claim:** C19, in the shape `mac_offset_root_bound` asks for: two different messages give block lists of the same
  length that differ, or block lists whose last blocks differ.
- **Reads as:** the same messages as above, different; then either the block lists have the same length and are
  different lists, or their last blocks — the length blocks — differ (`getLast?`; in Irl/Mac.lean the last block is
  `coeff bs.reverse 0`).
- **Does not say:** which block differs when the lengths agree; anything over F. The hypothesis of the MAC theorems is
  this disjunction with the blocks as field elements and a third case for a moved tag; carrying this Nat-level fact
  over to it needs GF(2^128) in Lean.
- **Rests on:** `blocksOf_injective`, `blocks16Go_length` (equal message lengths give equal block counts).

## Irl/OneTime.lean

### `Irl.mac_tag_hides_key`

```lean
theorem mac_tag_hides_key (keys pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs : List F) (t : F) :
    ((states keys pads).filter (macView bs t)).length = keys.length :=
  view_count pads hp hall bs t keys

/-- The forger's chance, conditioned on the view, is the offset bound's fraction with Δ = t' − t. -/
theorem macPadConditional_eq (keys pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs bs' : List F) (t t' : F) :
    macPadConditional keys pads bs t bs' t' = macForgeryProbability keys bs bs' (t' + -t) := by
```

- **Claim:** C25, the tag hides the key: the (message, tag) pair a forger sees is consistent with every key.
- **Reads as:** `states keys pads` is every pair (k, r) of a key from `keys` with a pad from `pads`; `pads` lists every
  element of F once (`hall`, `hp`); `macView bs t (k, r)` is mac.js's tagOf test, hornerFold k 0 bs + r = t. The
  states consistent with the view number exactly `keys.length`: one pad per key, whatever `keys` is (no hypothesis on
  it), so the tag rules out no key.
- **Does not say:** that r is uniform, which is what makes "consistent with every key" into "independent of k"
  (ledger C18); anything about k being used for a second message (F6.2's job).
- **Outside reading (1 December 2026):** true with a correction. It counts the consistent (k, r) states in total, which equals the number of keys; that each key has exactly one consistent pad follows from Pad.lean's `pad_exists` and `pad_unique`, not from this statement alone. The security reading also needs k and r drawn independently, not only each uniform; C25 now says so.
- **Rests on:** `pad_exists`, `pad_unique` (Irl/Pad.lean), `filter_length_one`, induction on `keys` (`view_count`).

### `Irl.macPadConditional_eq`

```lean
theorem macPadConditional_eq (keys pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs bs' : List F) (t t' : F) :
    macPadConditional keys pads bs t bs' t' = macForgeryProbability keys bs bs' (t' + -t) := by
```

- **Claim:** C25, the bridge: the forger's chance conditioned on the view is the offset bound's fraction.
- **Reads as:** `macPadConditional` is the fraction, among the states consistent with (bs, t), of those also consistent
  with (bs', t'), i.e. whose tag for bs' is t'. It equals `macForgeryProbability keys bs bs' (t' + -t)`
  (Irl/Probability.lean): the fraction of keys k with hornerFold k 0 bs' = hornerFold k 0 bs + (t' − t). This is
  why the MAC theorems may let the forger choose Δ freely: Δ is t' − t, and the pad cancels.
- **Does not say:** anything about the sizes of the two fractions; it is an identity of two rationals.
- **Outside reading (1 December 2026):** true as an equality of rational expressions. With no keys its denominator is 0 (Lean's division gives 0), so it is a conditional probability only for a nonempty key list, which `mac_pad_security` assumes.
- **Rests on:** `both_count` and `view_count` (each key contributes one state to the view and, if it fits the offset,
  one state to the forgery), `pad_shift` and `pad_shift_inv` (the field algebra of one pad).

### `Irl.mac_pad_security`

```lean
theorem mac_pad_security (keys pads : List F) (hk : PairwiseNeq keys) (hn : 0 < keys.length)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs bs' : List F) (t t' : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ t' ≠ t) :
    macPadConditional keys pads bs t bs' t' ≤ ((max bs.length bs'.length : Nat) : Rat) / (keys.length : Rat) := by
```

- **Claim:** C25, F6.3 end to end: a forger shown one (message, tag) under a one-time (k, r) succeeds with chance at
  most max(L, L′)/|keys|.
- **Reads as:** `keys` is a duplicate-free, non-empty key space, `pads` every element of F once; the forger saw (bs, t)
  and sends (bs', t'), where either the messages differ in the shape `blocks_differ` gives (same length, different
  lists; or different last blocks) or the tag moved (t' ≠ t). Among the states (k, r) consistent with the view, the
  fraction that make the forgery pass is at most max(L, L′)/|keys|, L and L′ the block counts.
- **Does not say:** that (k, r) is uniform and used once, which is what makes the fraction the forger's probability
  (ledger C18; F6.2's test); that the blocks are mac.js's blocks of some byte message (`blocks_differ` says it over
  Nat; the join is GF(2^128) in Lean); anything about a forger who sees two tags under one key (then the key is
  worthless, and the key book never allows it).
- **Rests on:** `macPadConditional_eq`, `mac_forgery_probability` (Irl/Probability.lean), `sf_eq_of_add_neg`.

### `Irl.mac_pad_security_gf128`

```lean
theorem mac_pad_security_gf128 (keys pads : List F) (hk : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs bs' : List F) (t t' : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ t' ≠ t) :
    macPadConditional keys pads bs t bs' t' ≤ ((max bs.length bs'.length : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** C25 with Tetelestai's key space: max(L, L′)/2^128.
- **Reads as:** `mac_pad_security` with `keys.length = 2^128`, the count of GF(2^128) (that there are 2^128 keys is
  the hypothesis `hsize`; that GF(2^128) exists is C17).
- **Does not say:** anything new; it fixes the denominator.
- **Rests on:** `mac_pad_security`.

## Irl/Gf2.lean
### `Irl.pmul_comm`

```lean
theorem pmul_comm (a b : Nat) : pmul a b = pmul b a := by
```

- **Claim:** C26, the carry-less product on bit-sets is commutative.
- **Reads as:** `pmul a b` is the product of two polynomials over GF(2) held as bit-sets in a Nat (bit i the
  coefficient of x^i): the XOR over the set bits i of a of `b <<< i`, summed over a bound on a's bit length that any
  sufficient bound gives alike (`pmulN_of_lt`). The two orders give the same number.
- **Does not say:** anything modulo a polynomial: this is GF(2)[x], not GF(2^128); that `Gcm.lean`'s `mulmod` is this
  product reduced (stage 2 of the plan in docs/formal.md section 23, not built).
- **Rests on:** `mod_xor_bit` (a number below 2^(N+1) is its low N bits XOR its bit N), `pmul_xor_left`,
  `pmul_xor_right`, `pmul_pow_left`, `pmul_pow_right`, induction on the bit bound. Axioms reported: `propext` and
  `Quot.sound` only.

### `Irl.pmul_assoc`

```lean
theorem pmul_assoc (a b c : Nat) : pmul (pmul a b) c = pmul a (pmul b c) := by
```

- **Claim:** C26, the carry-less product is associative.
- **Reads as:** (a·b)·c = a·(b·c) for bit-set polynomials over GF(2), as numbers.
- **Does not say:** anything about reduction modulo a polynomial, or about `mulmod`.
- **Rests on:** the same decomposition by the top bit, `pmul_xor_left` three times, `pmul_pow_left`,
  `pmul_shiftLeft_left` (x^k·a times b is x^k times a·b).

### `Irl.pmul_xor_left`

```lean
theorem pmul_xor_left (a a' b : Nat) : pmul (a ^^^ a') b = pmul a b ^^^ pmul a' b := by
```

- **Claim:** C26, the product distributes over XOR on the left (XOR is the sum of GF(2)[x]).
- **Reads as:** (a + a')·b = a·b + a'·b, with + the XOR of the bit-sets.
- **Does not say:** anything about `&&&` or `|||`, which are not the ring's operations.
- **Rests on:** `pmulN_xor_left` (bit by bit: `Nat.testBit_xor` and the case split `ite_xor_cond`), `pmul_eq` (one bound
  for the three products).

### `Irl.pmul_xor_right`

```lean
theorem pmul_xor_right (a b b' : Nat) : pmul a (b ^^^ b') = pmul a b ^^^ pmul a b' := by
```

- **Claim:** C26, the product distributes over XOR on the right.
- **Reads as:** a·(b + b') = a·b + a·b'.
- **Does not say:** more than the left law under commutativity would; it is proved directly, bit by bit.
- **Rests on:** `pmulN_xor_right` (`Nat.shiftLeft_xor_distrib`, `ite_xor_val`).

### `Irl.pmul_one_left`

```lean
theorem pmul_one_left (b : Nat) : pmul 1 b = b := by
```

- **Claim:** C26, 1 is the unit on the left.
- **Reads as:** the polynomial 1 (the number 1, bit 0 set) times b is b.
- **Does not say:** anything about any other unit; over GF(2) the only unit is 1.
- **Rests on:** `pmulN_succ` once: the single set bit of 1 contributes `b <<< 0`.

### `Irl.pmul_one_right`

```lean
theorem pmul_one_right (a : Nat) : pmul a 1 = a := by
```

- **Claim:** C26, 1 is the unit on the right: the XOR over the set bits i of a of 2^i is a.
- **Reads as:** a·1 = a, the bit decomposition of a number read as a polynomial identity.
- **Does not say:** anything beyond GF(2)[x].
- **Rests on:** induction on the bit bound with `pmulN_mod` (only a's bits below the bound matter) and `mod_xor_bit`.

## Irl/Gf2Mod.lean
### `Irl.pdivmod_spec`

```lean
theorem pdivmod_spec (a f : Nat) (hf : f ≠ 0) : pmul (pquot a f) f ^^^ prem a f = a ∧ prem a f < 2 ^ f.log2 := by
```

- **Claim:** C27, division with remainder in GF(2)[x]: a = q·f ⊕ r with r below 2^deg f.
- **Reads as:** for any polynomial f ≠ 0 (as a bit-set), `pdivmod a f` cancels a's top bit with f·x^(deg a − deg f)
  until what is left is below 2^deg f (deg is `Nat.log2`); `pquot` and `prem` are its two parts, and the product
  `pmul (pquot a f) f` XOR `prem a f` gives back a, with the remainder below 2^deg f.
- **Does not say:** that the quotient or remainder is unique (`prem_unique`); anything about f = 0 (excluded).
- **Rests on:** `pdivmodGo_spec` (the invariant q·f ⊕ a through each step, the step lowering a's degree because the two
  top bits cancel: `xor_lt_of_top`, `Nat.testBit_log2`), `pmul_xor_left`, `pmul_shiftLeft_left`.

### `Irl.prem_unique`

```lean
theorem prem_unique (f : Nat) (hf : f ≠ 0) (q r q' r' : Nat) (hr : r < 2 ^ f.log2) (hr' : r' < 2 ^ f.log2)
    (h : pmul q f ^^^ r = pmul q' f ^^^ r') : r = r' ∧ q = q' := by
```

- **Claim:** C27, the remainder is unique: two representations q·f ⊕ r = q'·f ⊕ r' with r, r' below 2^deg f agree.
- **Reads as:** the difference (q ⊕ q')·f equals r ⊕ r', which is below 2^deg f; a nonzero multiple of f has its top
  bit at or past deg f (`pmul_testBit_top`, `pmul_not_lt`), so q ⊕ q' = 0, and then r = r'.
- **Does not say:** anything when f = 0.
- **Rests on:** `pmul_testBit_top` (the top bit of a product of nonzero polynomials sits at the sum of the degrees),
  `xor_swap`, `xor_cancel`, `Nat.xor_lt_two_pow`.

### `Irl.pmulmod_assoc`

```lean
theorem pmulmod_assoc (f a b c : Nat) (hf : f ≠ 0) : pmulmod f (pmulmod f a b) c = pmulmod f a (pmulmod f b c) := by
```

- **Claim:** C27, multiplication modulo f is associative: `pmulmod f a b = prem (pmul a b) f`.
- **Reads as:** reducing a factor first does not change the remainder of the product (`prem_pmul_left`,
  `prem_pmul_right`, both from uniqueness), so associativity is `pmul_assoc` read through the remainder.
- **Does not say:** that the operands are below 2^deg f; the law holds for all a, b, c.
- **Rests on:** `prem_pmul_left`, `prem_pmul_right`, `pmul_assoc`. With `pmulmod_comm`, `pmulmod_one`, `pmulmod_xor` and
  `pmulmod_lt` (closure), the numbers below 2^deg f are a commutative ring under XOR and `pmulmod f`.

### `Irl.mulmod_eq_pmulmod`

```lean
theorem mulmod_eq_pmulmod (f a b : Nat) (hf : f.log2 = 128) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    mulmod f a b = pmulmod f a b := by
```

- **Claim:** C27, Gcm.lean's shift-and-reduce loop is multiplication in GF(2)[x]/(f).
- **Reads as:** for f of degree exactly 128 and a, b below 2^128, `mulmod f a b` — the loop field.js runs and the
  vectors (Irl/Vectors.lean) pin to mac.js by bytes — equals `prem (pmul a b) f`. `xtimes f a` is `prem (a <<< 1) f`
  (`xtimes_eq`), and the loop's accumulator is the reduced product of the bits of b consumed so far
  (`mulmodGo_spec`).
- **Does not say:** anything for polynomials of another degree (xtimes has 128 built in, as the code does), or for
  operands at or past 2^128.
- **Rests on:** `xtimes_eq`, `mulmodGo_spec` (induction on the bit count with `mod_two_pow_succ_xor`), `prem_pmul_right`,
  `prem_xor`, `prem_of_lt`.

### `Irl.mulmod_gcm_assoc`

```lean
theorem mulmod_gcm_assoc (a b c : Nat) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (hc : c < 2 ^ 128) :
    mulmod gcmPoly (mulmod gcmPoly a b) c = mulmod gcmPoly a (mulmod gcmPoly b c) := by
```

- **Claim:** C27, GF(2^128)'s multiplication as the code computes it is associative on the numbers below 2^128.
- **Reads as:** the three products are each `mulmod gcmPoly`, GCM's polynomial, `gcmPoly.log2 = 128` computed by the
  kernel (`gcmPoly_log2`); closure (`mulmod_gcm_lt`) keeps the intermediate products below 2^128.
- **Does not say:** that every nonzero element has an inverse (stage 3: Irl/Gf2Inv.lean and Irl/BenOr.lean, C28).
- **Rests on:** `mulmod_eq_pmulmod`, `pmulmod_assoc`, `mulmod_gcm_lt`.

### `Irl.mulmod_gcm_comm`

```lean
theorem mulmod_gcm_comm (a b : Nat) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) : mulmod gcmPoly a b = mulmod gcmPoly b a := by
```

- **Claim:** C27, commutativity of `mulmod gcmPoly` on the numbers below 2^128.
- **Reads as:** as stated; the loop treats its two operands differently (one shifted, one scanned bit by bit), and
  the theorem says the result does not depend on which is which.
- **Does not say:** anything past 2^128.
- **Rests on:** `mulmod_eq_pmulmod`, `pmulmod_comm`.

### `Irl.mulmod_gcm_xor`

```lean
theorem mulmod_gcm_xor (a b c : Nat) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (hc : c < 2 ^ 128) :
    mulmod gcmPoly a (b ^^^ c) = mulmod gcmPoly a b ^^^ mulmod gcmPoly a c := by
```

- **Claim:** C27, `mulmod gcmPoly` distributes over XOR, the field's addition, on the numbers below 2^128.
- **Reads as:** as stated.
- **Does not say:** anything past 2^128.
- **Rests on:** `mulmod_eq_pmulmod`, `pmulmod_xor`, `Nat.xor_lt_two_pow`.

### `Irl.mulmod_gcm_one`

```lean
theorem mulmod_gcm_one (a : Nat) (ha : a < 2 ^ 128) : mulmod gcmPoly 1 a = a := by
```

- **Claim:** C27, 1 is the unit of `mulmod gcmPoly` on the numbers below 2^128.
- **Reads as:** as stated (the number 1 is the polynomial 1).
- **Does not say:** anything about inverses.
- **Rests on:** `mulmod_eq_pmulmod`, `pmulmod_one`.

## Irl/Gf2Inv.lean
### `Irl.egcd_spec`

```lean
theorem egcd_spec (a b : Nat) :
    pmul (egcd a b).2.1 a ^^^ pmul (egcd a b).2.2 b = (egcd a b).1 ∧ PDvd (egcd a b).1 a ∧ PDvd (egcd a b).1 b :=
  egcdGo_spec (b + 1) a b (Nat.lt_succ_self b)

/-! ### The inverse -/

/-- The inverse of x modulo f: x's Bézout coefficient, reduced. -/
def pinv (f x : Nat) : Nat := prem (egcd f x).2.2 f

theorem pinv_lt (f x : Nat) (hf : f ≠ 0) : pinv f x < 2 ^ f.log2 := prem_lt _ f hf

theorem irreducible_ne_zero (f : Nat) (h : Irreducible f) : f ≠ 0 := by
```

- **Claim:** C28, Bézout in GF(2)[x]: `egcd a b` returns (d, u, v) with u·a ⊕ v·b = d and d dividing both a and b
  (`PDvd d a` is ∃ h, pmul d h = a).
- **Reads as:** the extended Euclidean algorithm, each step dividing the larger by the smaller (`pdivmod`) and
  combining the coefficients; the fuel b + 1 is enough because the remainder is below b.
- **Does not say:** that d is the greatest common divisor (only that it divides both, which is all the inverse needs);
  anything about running time.
- **Rests on:** `egcdGo_spec` (induction on the fuel, `pdivmod_spec` at each step), `pdvd_xor`, `pdvd_pmul`, `xor4`.

### `Irl.pmulmod_inv`

```lean
theorem pmulmod_inv (f x : Nat) (hirr : Irreducible f) (hx0 : x ≠ 0) (hx : x < 2 ^ f.log2) :
    pmulmod f x (pinv f x) = 1 := by
```

- **Claim:** C28, every nonzero element has an inverse when f is irreducible.
- **Reads as:** `Irreducible f` is 1 < f and every factorization pmul g h = f has g = 1 or h = 1 (1 is GF(2)[x]'s only
  unit); for such f and any nonzero x below 2^deg f, x times `pinv f x` (x's Bézout coefficient, reduced) is 1 modulo
  f. The divisor d of Bézout divides f, so it is 1 or f; d = f would make f divide x, impossible for a nonzero x below
  2^deg f since a nonzero multiple of f has its top bit at or past deg f.
- **Does not say:** that any particular f is irreducible; that the inverse is unique (it is, by the ring laws, but that
  is not stated here).
- **Rests on:** `egcd_spec`, `pmul_not_lt`, `prem_xor`, `prem_pmul_right`, `prem_of_lt`, `prem_eq`.

### `Irl.mulmod_gcm_inv`

```lean
theorem mulmod_gcm_inv (hirr : Irreducible gcmPoly) (x : Nat) (hx0 : x ≠ 0) (hx : x < 2 ^ 128) :
    mulmod gcmPoly x (pinv gcmPoly x) = 1 := by
```

- **Claim:** C28, the inverse in GF(2^128) as the code computes it, under gcmPoly's irreducibility.
- **Reads as:** if GCM's polynomial is irreducible, then for every nonzero x below 2^128, Gcm.lean's shift-and-reduce
  `mulmod gcmPoly x (pinv gcmPoly x)` is 1. The kernel computes two instances beside it (the inverses of x and x + 1).
- **Does not say:** that gcmPoly is irreducible: this theorem carries it as a hypothesis. Irl/BenOr.lean proves it
  (`gcm_poly_irreducible`, C17), and `mulmod_gcm_inv_of_ne_zero` is this theorem with the hypothesis discharged.
- **Rests on:** `mulmod_eq_pmulmod`, `pmulmod_inv`, `pinv_gcm_lt`.

## Irl/GF128.lean

### `Irl.hornerFold_val`

```lean
theorem hornerFold_val [GcmIrreducible] (k r : GF128) : ∀ (bs : List GF128) (acc : GF128),
    (hornerFold k acc bs + r).val = macTagMod gcmPoly k.val r.val acc.val (bs.map Subtype.val) := by
```

- **Claim:** C28 (and C3), the join: Mac.lean's generic loop, computed in GF(2^128), is Gcm.lean's loop on the numbers.
- **Reads as:** `GF128` is the numbers below 2^128 with XOR, `mulmod gcmPoly` and Euclid's inverse; `gf128Field` makes
  it a `SimpleField` under the class `GcmIrreducible` (that gcmPoly is irreducible: an instance since Irl/BenOr.lean). With it in scope,
  `hornerFold k acc bs + r`, Mac.lean's fold over field elements plus the pad, has as its number
  `macTagMod gcmPoly k.val r.val acc.val (bs.map GF128.val)` — the loop the vectors (Irl/Vectors.lean) pin to mac.js
  by bytes.
- **Does not say:** anything about mac.js itself beyond the vectors and SPARK's twin (C3, C23); the field axioms are
  not used in the proof (it is the instance's operations being the global ones), only needed for the statement to
  type.
- **Rests on:** induction on `bs`; `GF128.val_mul`, `GF128.val_add`.

### `Irl.blocksF_differ`

```lean
theorem blocksF_differ [GcmIrreducible] (m m' : List Nat) (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256)
    (hl : m.length < 2 ^ 128) (hl' : m'.length < 2 ^ 128) (hne : m ≠ m') :
    ((blocksF m).length = (blocksF m').length ∧ blocksF m ≠ blocksF m') ∨
      coeff (blocksF m').reverse 0 ≠ coeff (blocksF m).reverse 0 := by
```

- **Claim:** C28 (and C19), the join for the message: two different byte messages give element lists in the shape the
  forgery bound asks for.
- **Reads as:** `blocksF m` is mac.js's blocks of the bytes m as field elements (`blocksOf m` mapped through
  `GF128.ofNat`, the identity below 2^128, which every block is); for m ≠ m' of bytes below 256 and lengths below
  2^128, the lists have the same length and differ, or their last elements — `coeff bs.reverse 0`, the length
  blocks — differ. That disjunction is `mac_offset_root_bound`'s and `mac_pad_security`'s hypothesis with F = GF128.
- **Does not say:** which block differs when the lengths agree. The `GcmIrreducible` binder is there only because
  `coeff` needs a `SimpleField` for its zero past the list's end.
- **Rests on:** `blocksOf_injective`, `blocks16Go_length` (Irl/Blocks.lean), `blocksF_map_val`,
  `coeff_reverse_zero_last`.

### `Irl.macView_bytes`

```lean
theorem macView_bytes [GcmIrreducible] (m : List Nat) (hb : ∀ b ∈ m, b < 256) (t k r : GF128) :
    macView (blocksF m) t (k, r) = decide (macTagMod gcmPoly k.val r.val 0 (blocksOf m) = t.val) := by
```

- **Claim:** C28, the forger's view in the code's own terms.
- **Reads as:** OneTime.lean's view test `macView (blocksF m) t (k, r)` — "hornerFold k 0 (blocks) + r = t" — is the
  Boolean "macTagMod gcmPoly k.val r.val 0 (blocksOf m) = t.val": the state (k, r) is consistent with the view exactly
  when mac.js's tag of the bytes m under (k, r), as the vectors pin it, is t.
- **Does not say:** anything about the probability; it identifies the event.
- **Rests on:** `hornerFold_val`, `blocksF_map_val`, `decide_eq_decide`.

### `Irl.mac_pad_security_bytes`

```lean
theorem mac_pad_security_bytes [GcmIrreducible] (m m' : List Nat) (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256)
    (hl : m.length < 2 ^ 128) (hl' : m'.length < 2 ^ 128) (t t' : GF128) (hdiff : m ≠ m' ∨ t' ≠ t) :
    macPadConditional allGF128 allGF128 (blocksF m) t (blocksF m') t'
      ≤ ((max (blocksOf m).length (blocksOf m').length : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** C28, F6.3 for mac.js on byte messages, with the key and the pad drawn from all of GF(2^128).
- **Reads as:** `allGF128` lists every element once (`allGF128_pairwiseNeq`, `allGF128_complete`, length 2^128); m and
  m' are byte messages, t and t' tags, and either the messages differ or the tag moved; among the states (k, r) in
  GF(2^128)² consistent with the view (mac.js's tag of m is t, by `macView_bytes`), the fraction that also make the
  forgery pass is at most max(L, L′)/2^128, L and L′ the block counts `(blocksOf m).length` (16-byte blocks plus the
  length block).
- **Does not say:** that (k, r) is drawn uniformly and used once (ledger C18), which makes the fraction the forger's
  probability; that gcmPoly is irreducible (the class hypothesis, which Irl/BenOr.lean discharges:
  `mac_pad_security_gcm` is this theorem without it); that mac.js is `macTagMod ∘ blocksOf` beyond the
  sixteen vectors and SPARK's twin (C3, C5, C23).
- **Rests on:** `mac_pad_security_gf128` (Irl/OneTime.lean), `blocksF_differ`, the `allGF128` lemmas (proved for every
  size n, so nothing ever looks inside the list of 2^128 elements).

### `Irl.gf128_char2`

```lean
theorem gf128_char2 : ∀ b : GF128, b + b = 0 := by
```

- **Claim:** C4 (its hypothesis): GF(2^128) as the code computes it has characteristic 2, which the AMD bound needs.
- **Reads as:** for every element b of GF128 (the numbers below 2^128 with XOR as addition), b + b = 0.
- **Does not say:** anything about multiplication; it needs no irreducibility (addition is XOR).
- **Rests on:** `GF128`, its `Add` and `Zero` (Irl/GF128.lean).
- **Outside reading of the corrections (1 December 2026):** true; with the field structure, the characteristic the generic AMD bound needs.

### `Irl.amdTag_val`

```lean
theorem amdTag_val [GcmIrreducible] (s : List GF128) (x : GF128) :
    (amdTag s x).val = amdTagMod gcmPoly (s.map Subtype.val) x.val := by
```

- **Claim:** C4, C28: the AMD tag the bound is about is the loop Lean computes on the numbers, `amdTagMod gcmPoly`, which the vectors (Irl/Vectors.lean) pin to shares.js's output.
- **Reads as:** for any list s of GF128 elements and any x, the number under `amdTag s x` (Amd.lean's x^(d+2) + s_1·x + … + s_d·x^d, in the field GF128 makes under the irreducibility class) equals `amdTagMod gcmPoly` run on the numbers of s and x.
- **Does not say:** that shares.js is `amdTagMod` beyond the vectors (that is the vectors, C23, and the tests); anything about the byte encoding of s (the length byte and the padding to d odd blocks are shares.js's `amdEncode`, read, not proved here).
- **Rests on:** `amdTag`, `amdTag_spec`, `amdTagMod`, `powF`, `powmod`, `mulmod_gcm_comm`, the field instance under `GcmIrreducible`.
- **Outside reading of the corrections (1 December 2026):** true, for every list of elements, not only the vectors' cases; it equates two Lean computations, so shares.js rests on the vectors and the tests, as said above.

### `Irl.amdPasses_val`

```lean
theorem amdPasses_val [GcmIrreducible] (s s' : List GF128) (a c x : GF128) :
    amdPasses s s' a c x = decide (amdTagMod gcmPoly (s'.map Subtype.val) (x.val ^^^ a.val) =
      amdTagMod gcmPoly (s.map Subtype.val) x.val ^^^ c.val) := by
```

- **Claim:** C4: the tamper check of the bound is the check on numbers: the changed encoding's tag at x moved by a equals the true tag at x, XOR c.
- **Reads as:** for any s, s′, a, c, x in GF128, `amdPasses s s′ a c x` (the generic check, `amdTag s′ (x + a) = amdTag s x + c`) is true exactly when `amdTagMod gcmPoly` on s′'s numbers at x XOR a equals `amdTagMod gcmPoly` on s's numbers at x, XOR c.
- **Does not say:** how an attacker's change to written shares becomes such an offset (Shamir's linearity, read in IRL-012, not proved here); that shares.js compares the tag's bytes this way (the code's `amdDecode`, read).
- **Rests on:** `amdTag_val`, `GF128.val_add`, `Subtype.ext_iff`.
- **Outside reading of the corrections (1 December 2026):** true; it joins the whole acceptance check, not only the tag. Byte decoding, input checks and Shamir's reconstruction are outside it, as said above.

### `Irl.amd_tamper_security_field`

```lean
theorem amd_tamper_security_field [GcmIrreducible] (d : Nat) (hodd : d % 2 = 1) (s s' : List GF128)
    (hs : s.length = d) (hs' : s'.length = d) (a c : GF128) (hoff : ¬(s' = s ∧ a = 0 ∧ c = 0)) :
    amdTamperProbability allGF128 s s' a c ≤ ((d + 1 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** C4: F6.5 with x drawn from all of GF(2^128) as the code computes it, under gcmPoly's irreducibility.
- **Reads as:** with `GcmIrreducible`, for d odd, s and s′ of d elements each, and a, c with (s′, a, c) not (s, 0, 0), the fraction of all 2^128 elements x at which `amdPasses s s′ a c x` holds is at most (d + 1)/2^128.
- **Does not say:** that x is drawn uniformly, or that the change was fixed independently of x (both the model, C18 and C4); it assumes irreducibility, which `amd_tamper_security_gcm` discharges.
- **Rests on:** `amd_tamper_probability_gf128`, `gf128_char2`, `allGF128_pairwiseNeq`, `allGF128_length`.
- **Outside reading of the corrections (1 December 2026):** true; it counts a fraction of the field's elements, which is a probability only with x uniform and the change independent of it.

## Irl/CurvatureTrees.lean

### `Irl.gauss_bonnet_mixed`

```lean
theorem gauss_bonnet_mixed (w : Rat) (m n : Nat) (hw : 0 < w) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    integrated2 w m n = if w * w ≤ (m : Rat) * n then 0 else -2 * (w * w - m * n) / ((w + m) * (w + n)) := by
```

- **Claim:** C29, Theorem V between two different branching numbers (docs/research/curvature-trees.md, Theorem 5(c)).
- **Reads as:** in a unit-weight tree, re-weight one edge e = (u, v) to w, where u has m other neighbours and v has n
  (m, n ≥ 2 as natural numbers) and every neighbour has degree at least 2; `integrated2 w m n` is the sum, over e and
  the m + n edges beside it, of each edge's curvature change from the unit tree (`kappaE2`, `kappaF2_change`; a
  neighbour edge's far degree enters its curvature but not its change). It is 0 for w² ≤ mn and
  −2(w² − mn)/((w + m)(w + n)) past it: the critical weight is the geometric mean of the branching numbers, and at
  m = n = p the statement is Curvature.lean's (`integrated2_regular`).
- **Does not say:** that no other edge of the tree moves — that is the note's Theorem 5(a), proved on paper, and the
  solver's measurement; anything about weights elsewhere in the tree.
- **Outside reading (1 December 2026):** true with a correction: the same locality boundary as the regular tree's theorem; it is about the defined local transport and integrated change, not a whole weighted tree instantiated and checked, and real social graphs have cycles and communities a tree hasn't.
- **Rests on:** `costE2_le`, `costE2_achieved`, `costF2_le`, `costF2_achieved` (primal–dual certificates of the two
  transport costs), `side_identity`, `unit_identity`, `combine`, `combine_deficit`, `gauss_bonnet_mixed_subcritical`,
  `pinch_deficit_mixed`.

### `Irl.pinch_deficit_mixed`

```lean
theorem pinch_deficit_mixed (w m n : Rat) (hw : 0 < w) (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m * n < w * w) :
    integrated2 w m n = -2 * (w * w - m * n) / ((w + m) * (w + n)) := by
```

- **Claim:** C29, the supercritical half on its own: past the critical weight the tree loses exactly
  2(w² − mn)/((w + m)(w + n)) over the edges that move.
- **Reads as:** as `gauss_bonnet_mixed`, for real m, n ≥ 2 with mn < w²; `pinch_deficit_mixed_neg` says the value is
  negative.
- **Does not say:** anything about the subcritical regime.
- **Outside reading (1 December 2026):** true with a correction: the same boundary as `gauss_bonnet_mixed`.
- **Rests on:** `kappaE2_supercritical`, `kappaE2_one`, `side_identity`, `unit_identity`, `combine_deficit`,
  `neg_two_div`.

## Irl/Fermat.lean

### `Irl.fermat`

```lean
theorem fermat (q a : Nat) (hq : Irreducible q) (ha : a < 2 ^ q.log2) : ppow q a (2 ^ q.log2) = a := by
```

- **Claim:** C17, the lemma under it: Fermat's little theorem in GF(2)[x]/q.
- **Reads as:** q is a bit-polynomial (bit i the coefficient of x^i) that is `Irreducible`: greater than 1, and every
  factorization `pmul g h = q` has g = 1 or h = 1. a is a residue modulo q, a number below 2^(deg q), and `ppow q a k`
  is a multiplied by itself k times with `pmulmod q`, starting from 1. Then a^(2^(deg q)) = a.
- **Does not say:** anything for a q that isn't irreducible, where it fails in general; which q are irreducible.
- **Rests on:** `pmulmod_inv` (Bézout's inverse, Irl/Gf2Inv.lean), `pmulmod_eq_zero` and `pmulmod_cancel` (no zero
  divisors, cancellation), `prodmod_perm` (a product doesn't depend on the order of its factors), `prodmod_map`,
  `fermat_pred` (the 2^n − 1 nonzero residues multiplied by a are the same residues reordered, so their product is
  a^(2^n − 1) times itself), and core Lean's `List.perm_ext_iff_of_nodup`.

### `Irl.x_pow_two_pow_dvd`

```lean
theorem x_pow_two_pow_dvd (g : Nat) (hg : Irreducible g) : prem ((1 <<< (2 ^ Nat.log2 g)) ^^^ 2) g = 0 := by
```

- **Claim:** C17; it is IRL-001's statement word for word (`OP001.Target` in `targets/Targets.lean`, with
  `Irreducible2` the same definition as `Irreducible`).
- **Reads as:** for an irreducible g of degree d = `Nat.log2 g`, the remainder of x^(2^d) + x, the bit-set
  `(1 <<< 2^d) ^^^ 2`, on division by g is 0: g divides x^(2^d) + x.
- **Does not say:** the converse (every factor of x^(2^d) + x has degree dividing d), which nothing here needs.
- **Rests on:** `fermat` applied to x mod g, `prem_monomial` (x^k mod g is (x mod g)^k), `prem_xor`.

## Irl/BenOr.lean

### `Irl.gcm_benor_test`

```lean
theorem gcm_benor_test : benOr128 gcmPoly = true := by
```

- **Claim:** C17, the computation.
- **Reads as:** the kernel ran `benOr128 gcmPoly`: starting from x, 64 squarings modulo gcmPoly with Gcm.lean's
  `mulmod` (the code's loop, each square carried to the next), and after the d-th, Euclid's algorithm (`egcd`) on
  gcmPoly and x^(2^d) + x, checking that the gcd is 1. It came out `true`. Two reducible polynomials of degree 128
  make it `false`, checked beside it.
- **Does not say:** anything about irreducibility by itself; `gcm_poly_irreducible` is the theorem that uses it.
- **Rests on:** `benOrGo`, `mulmod`, `egcd`, `gcmPoly`; the kernel's and each checker's big-number arithmetic (the Nat
  extensions), part of the trusted base for this theorem and for the ones that use it.

### `Irl.gcm_poly_irreducible`

```lean
theorem gcm_poly_irreducible : Irreducible gcmPoly := by
```

- **Claim:** C17: x^128 + x^7 + x^2 + x + 1 is irreducible over GF(2), so GF(2^128) is a field. It is IRL-002's
  statement (`OP002.Target` is `Irreducible2 gcmPoly`).
- **Reads as:** gcmPoly, the bits of x^128 + x^7 + x^2 + x + 1 (bit 128, and 135 below it), is greater than 1, and
  whenever `pmul a b = gcmPoly`, a = 1 or b = 1.
- **Does not say:** that gcmPoly is the polynomial field.js reduces by: the MAC and AMD vectors in Irl/Vectors.lean,
  computed by field.js and recomputed by `mulmod gcmPoly`, are the check that it is, with SPARK's proof of the
  multiplication (C5).
- **Rests on:** `gcm_benor_test` through `benOrGo_spec` and `egcd_spec`; `log2_pmul` and `exists_irreducible_factor`
  (a factorization has a factor of degree at most 64, and that factor an irreducible factor); `x_pow_two_pow_dvd`
  (IRL-001); `frob_gcm_eq_prem` (the squaring loop computes x^(2^d) mod gcmPoly).

### `Irl.mulmod_gcm_inv_of_ne_zero`

```lean
theorem mulmod_gcm_inv_of_ne_zero (x : Nat) (hx0 : x ≠ 0) (hx : x < 2 ^ 128) :
    mulmod gcmPoly x (pinv gcmPoly x) = 1 := by
```

- **Claim:** C28; IRL-003 (`OP003.Target` asks for some inverse below 2^128; this names it).
- **Reads as:** for every nonzero x below 2^128, Gcm.lean's `mulmod gcmPoly x (pinv gcmPoly x)` is 1:
  `mulmod_gcm_inv` with its hypothesis discharged by `gcm_poly_irreducible`.
- **Does not say:** how field.js inverts, if it does; `pinv` is Euclid's algorithm in Lean.
- **Rests on:** `mulmod_gcm_inv`, `gcm_poly_irreducible`.

### `Irl.mac_pad_security_gcm`

```lean
theorem mac_pad_security_gcm (m m' : List Nat) (hb : ∀ b ∈ m, b < 256) (hb' : ∀ b ∈ m', b < 256)
    (hl : m.length < 2 ^ 128) (hl' : m'.length < 2 ^ 128) (t t' : GF128) (hdiff : m ≠ m' ∨ t' ≠ t) :
    macPadConditional allGF128 allGF128 (blocksF m) t (blocksF m') t'
      ≤ ((max (blocksOf m).length (blocksOf m').length : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** C28 (and C25): F6.3 for mac.js on byte messages over the code's own GF(2^128), nothing assumed about the
  field.
- **Reads as:** `mac_pad_security_bytes` with the `GcmIrreducible` instance this file provides (`gcmIrreducible`, from
  `gcm_poly_irreducible`): the same statement with no class hypothesis.
- **Does not say:** that (k, r) is drawn uniformly and used once (C18), which makes the fraction the forger's
  probability; that mac.js is `macTagMod ∘ blocksOf` beyond the sixteen vectors and SPARK's twin (C3, C5, C23).
- **Rests on:** `mac_pad_security_bytes`, `gcmIrreducible`.

### `Irl.amd_tamper_security_gcm`

```lean
theorem amd_tamper_security_gcm (d : Nat) (hodd : d % 2 = 1) (s s' : List GF128) (hs : s.length = d)
    (hs' : s'.length = d) (a c : GF128) (hoff : ¬(s' = s ∧ a = 0 ∧ c = 0)) :
    amdTamperProbability allGF128 s s' a c ≤ ((d + 1 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** C4: F6.5 over the code's own GF(2^128), nothing assumed about the field.
- **Reads as:** the same bound as `amd_tamper_security_field`, with GCM's polynomial proved irreducible (`gcmIrreducible`, Ben-Or) instead of assumed.
- **Does not say:** that x is uniform and the change independent of it (C18, C4); anything about the byte encoding beyond the elements.
- **Rests on:** `amd_tamper_security_field`, the instance `gcmIrreducible` (`gcm_poly_irreducible`).
- **Outside reading of the corrections (1 December 2026):** true; "nothing assumed" is about the field's construction, not the protocol, which still needs x uniform (C18).

## What no theorem here says

- That the JavaScript is the mathematics: SPARK proves the code is the construction (sections 12 to 16) and runs
  beside the JavaScript; the vectors pin the Lean loops and the Lean splitting to the code's outputs on real bytes
  and elements. The generic theorems and the Lean loops are now joined by theorems (Irl/GF128.lean: `hornerFold_val`,
  `blocksF_differ`, `macView_bytes`), and since Irl/BenOr.lean with nothing assumed about the field (gcmPoly is proved
  irreducible, C17); what is still read, not proved, is that field.js and mac.js are those loops beyond the sixteen
  vectors.
- That k, r and x are uniform and used once (the key book), or that the one-time constructions are composed
  safely (docs/tetelestai.md, docs/kintsugi.md). The pad and threshold theorems count solutions — one pad per
  (hash, tag), one polynomial per (shares, secret); the uniform draw that turns a count into a probability is
  C18, and stays outside Lean.
- That Rabin's criterion holds (the irreducibility it was cited for is proved by Ben-Or's test instead), or that
  locality holds on the infinite tree: cited and argued, respectively.


## Irl/AmdScale.lean

Added 2 December 2026 for version 2 recovery sheets (IRL-015). Not yet read by the outside reader or the owner.

### `Irl.amd_scale_root_bound`

```lean
theorem amd_scale_root_bound
    (char2 : ∀ b : F, b + b = 0)
    (d j : Nat) (hpow : d + 1 = 2 ^ j)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (g a c : F) (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (xs : List F) (hpw : PairwiseNeq xs)
    (hpass : ∀ x ∈ xs, amdTag s' (g * x + a) = g * amdTag s x + c) :
    xs.length ≤ d + 2 := by
```

- **Claim:** C31: a version 2 sheet whose point was changed, which scales the encoding by g as well as shifting it,
  passes for at most d + 2 values of x when g is neither 0 nor 1.
- **Reads as:** in a field of characteristic 2, with d + 1 a power of 2, for blocks s and s′ of length d, any g other
  than 0 and 1 and any a, c: the set of x at which the scaled and shifted encoding still checks (the tag of s′ at
  g·x + a equals g times the tag of s at x, plus c) has at most d + 2 members. s′, a and c are fixed before x is
  counted, and nothing is assumed about who knows s.
- **Does not say:** that a changed sheet becomes such a scaling: that is Shamir's linearity over the same field
  (version 2's `splitV2` and `combineV2`), shown in the tests for 2 of 3 and argued in docs/open-problems.md, not
  proved here; anything for g = 0 (the forger then decides the answer; it happens for k of 3 or more) or g = 1 (a
  changed value: `amd_offset_root_bound`); anything for version 1, whose scaling is byte by byte in GF(2^8).
- **Rests on:** `amdTag`, `PairwiseNeq`, `char2` and `d + 1 = 2 ^ j` as hypotheses; the Frobenius step
  ((x + y)^(2^j) = x^(2^j) + y^(2^j)) proved in the file.

### `Irl.amd_scale_probability`

```lean
theorem amd_scale_probability [DecidableEq F]
    (char2 : ∀ b : F, b + b = 0)
    (d j : Nat) (hpow : d + 1 = 2 ^ j)
    (s s' : List F) (hs : s.length = d) (hs' : s'.length = d)
    (g a c : F) (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (xs : List F) (hpw : PairwiseNeq xs) (hn : 0 < xs.length) :
    amdScaleProbability xs s s' g a c ≤ ((d + 2 : Nat) : Rat) / (xs.length : Rat) := by
```

- **Claim:** C31, as a fraction: with x drawn from a duplicate-free list, a scaled forgery passes for at most
  (d + 2)/|xs| of it.
- **Reads as:** the count above, divided by the list's length.
- **Does not say:** that x is drawn uniformly (shares.js draws it from `crypto.getRandomValues`, or the given source).
- **Rests on:** `amd_scale_root_bound`, `pairwiseNeq_filter`, `rat_div_le_div`.

### `Irl.amd_scale_security_gcm`

```lean
theorem amd_scale_security_gcm (d j : Nat) (hpow : d + 1 = 2 ^ j) (s s' : List GF128) (hs : s.length = d)
    (hs' : s'.length = d) (g a c : GF128) (hg0 : g ≠ 0) (hg1 : g ≠ 1) :
    amdScaleProbability allGF128 s s' g a c ≤ ((d + 2 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** C31 over GF(2^128) as the code computes it, with nothing assumed: (d + 2)/2^128.
- **Reads as:** with x ranging over all of GF(2^128), a scaled forgery passes with probability at most (d + 2)/2^128.
- **Does not say:** what g is for a given forgery (the points fix it), or that it isn't 0.
- **Rests on:** `amd_scale_probability`, `gf128_char2`, GCM's polynomial proved irreducible (`gcm_poly_irreducible`).

## What no theorem here says

- That the JavaScript is the mathematics: SPARK proves the code is the construction (sections 12 to 16) and runs
  beside the JavaScript; the vectors pin the Lean loops and the Lean splitting to the code's outputs on real bytes
  and elements. The generic theorems and the Lean loops are now joined by theorems (Irl/GF128.lean: `hornerFold_val`,
  `blocksF_differ`, `macView_bytes`), and since Irl/BenOr.lean with nothing assumed about the field (gcmPoly is proved
  irreducible, C17); what is still read, not proved, is that field.js and mac.js are those loops beyond the sixteen
  vectors.
- That k, r and x are uniform and used once (the key book), or that the one-time constructions are composed
  safely (docs/tetelestai.md, docs/kintsugi.md). The pad and threshold theorems count solutions — one pad per
  (hash, tag), one polynomial per (shares, secret); the uniform draw that turns a count into a probability is
  C18, and stays outside Lean.
- That Rabin's criterion holds (the irreducibility it was cited for is proved by Ben-Or's test instead), or that
  locality holds on the infinite tree: cited and argued, respectively.


## Irl/Quote.lean

### `Irl.quoted_no_angle`

```lean
theorem quoted_no_angle (s : List Char) : '<' ∉ quoted s ∧ '>' ∉ quoted s := by
```

- **Claim:** C30: whatever words a person writes, the quoted words a moderation prompt carries hold no `<` and no `>`.
- **Reads as:** for every list of characters s, the model of moderation.js's `quoted` (JSON.stringify as ECMA-262
  writes a string, then `<` and then `>` replaced by `\u003c` and `\u003e`) produces a list with no `<` in it and no
  `>` in it.
- **Does not say:** that the model is the code (the vectors at the end of the file are moderation.js's own output,
  checked there and in tests/comment-review.test.js, not a proof of the JavaScript); anything about lone UTF-16
  surrogates, which the model's `Char` can't hold; that a reviewer can't be steered by plain words (it says no tag
  or `<|…|>` token can be spelled, which is the special-token attack, nothing more).
- **Outside reading (1 December 2026):** true with corrections. It is escaping, not immunity to prompt injection: no tag or `<|…|>` token can be spelled from `<` and `>`, but plain words can still try to steer a model, and the tokenizer is outside the model. It is over strings of Unicode scalar values, and moderation.js passes strings only. C30 and moderation.js's comments now say so.
- **Rests on:** `quoted`, `stringify`, `jsonEsc`, `replaceAll`, `hexChar`.

### `Irl.parse_quoted`

```lean
theorem parse_quoted (s rest : List Char) : parse (quoted s ++ rest) = some (s, rest) := by
```

- **Claim:** C30: a JSON reader of the quoted words gets back exactly the words, and stops exactly at their closing
  quote.
- **Reads as:** for all characters s and any text `rest` after them, the model JSON string reader (`parse`: a quote,
  then characters, the escapes \", \\, \/, \b, \f, \n, \r, \t and \uXXXX below U+D800, then a quote) reads
  `quoted s ++ rest` as exactly s, leaving exactly `rest`.
- **Does not say:** that the reviewer reads JSON this way (it says the quoting is undone by a strict reader and ends
  where it should, so words can't run on past their quote); anything about escapes the model reader refuses (it is
  stricter than JSON: no surrogate escapes), which quoting never writes.
- **Outside reading (1 December 2026):** true with a correction: `parse` reads this encoder's output (it refuses escapes quoting never writes, such as `\u` escapes at or above U+D800); it is not a full JSON string parser.
- **Rests on:** `quoted`, `parse`, `parseBody`, `hex4`, `hexVal`, `shortEsc`.

### `Irl.quoted_injective`

```lean
theorem quoted_injective (s t : List Char) (h : quoted s = quoted t) : s = t := by
```

- **Claim:** C30: two different words never quote alike.
- **Reads as:** if the quoted forms of s and t are equal, then s and t are equal.
- **Does not say:** anything beyond the model (as above).
- **Rests on:** `parse_quoted`.
- **Outside reading of the corrections (1 December 2026):** true of scalar-value strings, as stated. moderation.js now makes the words well-formed before quoting (a lone surrogate becomes U+FFFD), and that step isn't injective on JavaScript's strings: two malformed ones can quote alike. The claim is about the words as quoted.

## Irl/Galactic.lean

The galactic budget (docs/tetelestai.md, "The galactic budget"): the arithmetic of a quoted claim that one reported
quantum lattice algorithm would need more than 2^1000 operations to read one ML-KEM message (the quote's figure for that algorithm
under its own cost model, not checked here), and Tetelestai's forgery bound, which has no amount of computing in it at all.
The notes were corrected after the outside reading of 2 December (the physical budget's exponent, the algorithm's figure, the
physical and adversarial scope), and six theorems added in answer to it.

### `Irl.ticks_between`

```lean
theorem ticks_between (T t0 tP : Nat)
    (hT : T * tP ≤ t0) (hT1 : t0 < (T + 1) * tP)
    (h0lo : ageLo ≤ t0) (h0hi : t0 ≤ ageHi) (hplo : planckLo ≤ tP) (hphi : tP ≤ planckHi) :
    8 * 10 ^ 60 ≤ T ∧ T ≤ 81 * 10 ^ 59 := by
```

- **Claim:** The Planck ticks since the Big Bang lie between 8.0e60 and 8.1e60.
- **Reads as:** For any age t0 in Planck 2018's 13.787 ± 0.020 Gyr and any Planck time tP in CODATA's 5.391247(60)e-44 s (both in units of 1e-50 s), the whole number of ticks T with T·tP ≤ t0 < (T+1)·tP is between 8·10^60 and 8.1·10^60 (central value about 8.07e60).
- **Does not say:** that the age or the Planck time are those values: the intervals are measured, and are inputs.
- **Rests on:** `omega`, `Nat.mul_le_mul_left`, `Nat.mul_le_mul_right`, two comparisons of whole numbers by `decide`.

### `Irl.quote_at_2pow266_exceeds`

```lean
theorem quote_at_2pow266_exceeds (T : Nat) (hT : 8 * 10 ^ 60 ≤ T) :
    2 ^ 1000 < nestedAtoms (2 ^ 266) * T := by
```

- **Claim:** The quoted picture, at its own 2^266 atoms, passes 2^1000.
- **Reads as:** With A = 2^266 atoms, three levels of them (A·A·A computers), each doing one operation per Planck tick for at least 8·10^60 ticks, the total is more than 2^1000. As quoted, "not enough time" is narrowly false (log2 ≈ 1000.33).
- **Does not say:** anything about the algorithm: its cost of more than 2^1000 is the quote's figure for one reported quantum algorithm under its own cost model, not the cheapest attack on ML-KEM and not a lower bound on every attack (ML-KEM-512 is NIST security category 1); nor that one operation per atom per tick is physical (see `physical_budget_holds`).
- **Rests on:** `decide` on whole numbers (no axioms).

### `Irl.quote_at_1e80_holds`

```lean
theorem quote_at_1e80_holds (T : Nat) (hT : T ≤ 81 * 10 ^ 59) :
    nestedAtoms (10 ^ 80) * T < 2 ^ 1000 := by
```

- **Claim:** The same picture at 10^80 atoms stays under 2^1000.
- **Reads as:** With A = 10^80 (log2 ≈ 265.75) and at most 8.1·10^60 ticks, A·A·A·T < 2^1000 (log2 ≈ 999.6): the picture holds, by a factor of about 1.3. Sensitive to the atom count.
- **Does not say:** that the universe has 10^80 atoms (an estimate, usually given as 10^78 to 10^82).
- **Rests on:** `decide` on whole numbers (no axioms).

### `Irl.physical_budget_holds`

```lean
theorem physical_budget_holds :
    2 * (2 ^ 266 * 2 ^ 266) * (4 * (10 ^ 55 * lightSpeed ^ 2) * (436 * 10 ^ 15)) * 10 ^ 42 < 2 ^ 1000 * planckH := by
```

- **Claim:** Under stated assumptions, the modelled budget stays under 2^1000.
- **Reads as:** Counting each elementary operation as one orthogonal-state step, so at most 4E/h a second for mean energy E above the ground state (Margolus–Levitin); 2·A·A universes (A = 2^266), each of at most 10^55 kg (E ≤ Mc², c exact), each running at most 4.36e17 s, h = 6.62607015e-34 J s exact: fewer than 2^1000 operations (log2 ≈ 942.84; this entry said 942.4 until the outside reading of 2 December corrected it). Multiplied through by h, it is one inequality between whole numbers.
- **Does not say:** that physics forbids more: it checks fixed arithmetic. That an orthogonal-state step is the right unit for an attack's operation, that the nested universes are anything but a thought experiment, or that 10^55 kg bounds a universe's mass (the Cosmos package's bound; about 3e54 kg is the estimate) are assumptions, not proved.
- **Rests on:** `decide` on whole numbers (no axioms).

### `Irl.physical_budget_margin`

```lean
theorem physical_budget_margin :
    2 ^ 57 * (2 * (2 ^ 266 * 2 ^ 266) * (4 * (10 ^ 55 * lightSpeed ^ 2) * (436 * 10 ^ 15)) * 10 ^ 42)
      < 2 ^ 1000 * planckH := by
```

- **Claim:** With a factor 2^57 to spare.
- **Reads as:** 2^57 times the operations of `physical_budget_holds` is still under 2^1000 (the margin is 2^57.16).
- **Does not say:** more than `physical_budget_holds` does, but how far inside the bound it is.
- **Rests on:** `decide` on whole numbers (no axioms).

### `Irl.tetelestai_budget_free`

```lean
theorem tetelestai_budget_free (keys pads : List F) (hk : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs : List F) (t : F) (Lmax : Nat) (hbs : bs.length ≤ Lmax)
    (attacker : List F → F → Nat → List F × F)
    (hlen : ∀ n, (attacker bs t n).1.length ≤ Lmax)
    (hnew : ∀ n, (bs.length = (attacker bs t n).1.length ∧ bs ≠ (attacker bs t n).1)
      ∨ coeff (attacker bs t n).1.reverse 0 ≠ coeff bs.reverse 0 ∨ (attacker bs t n).2 ≠ t) :
    ∀ n, macPadConditional keys pads bs t (attacker bs t n).1 (attacker bs t n).2
      ≤ (Lmax : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** Tetelestai's forgery bound has no budget in it.
- **Reads as:** Any attacker that computes a forgery from the message and tag it saw, for any number of steps n, sends one that passes with probability at most Lmax/2^128, if every forgery it could send is new and at most Lmax blocks. The right-hand side has no n: no amount of computing moves it.
- **Does not say:** anything about attackers outside the classical interface (quantum queries to the MAC, entangled side information); anything about many tries (each checked against a fresh one-time key: not yet a theorem); anything about confidentiality (it bounds forgery and encrypts nothing); that keys and pads are uniform (the key book's randomness, docs/tetelestai.md).
- **Rests on:** `mac_pad_security_gf128`, `rat_div_le_div`.

### `Irl.tetelestai_budget_free_16MiB`

```lean
theorem tetelestai_budget_free_16MiB (keys pads : List F) (hk : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (bs : List F) (t : F) (hbs : bs.length ≤ 2 ^ 20)
    (attacker : List F → F → Nat → List F × F)
    (hlen : ∀ n, (attacker bs t n).1.length ≤ 2 ^ 20)
    (hnew : ∀ n, (bs.length = (attacker bs t n).1.length ∧ bs ≠ (attacker bs t n).1)
      ∨ coeff (attacker bs t n).1.reverse 0 ≠ coeff bs.reverse 0 ∨ (attacker bs t n).2 ≠ t) :
    ∀ n, macPadConditional keys pads bs t (attacker bs t n).1 (attacker bs t n).2
      ≤ ((2 ^ 20 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** For block lists up to 2^20 blocks: at most 2^20/2^128 = 2^-108, for any budget.
- **Reads as:** `tetelestai_budget_free` with Lmax = 2^20 blocks. With mac.js's encoding that is messages up to 16,777,200 bytes, not a full 16 MiB (`blocksOf_length_16MiB`); `tetelestai_budget_free_bytes` states it on the bytes.
- **Does not say:** anything new; it fixes Lmax.
- **Rests on:** `tetelestai_budget_free`.

### `Irl.blocks16Go_length_le`

```lean
theorem blocks16Go_length_le (fuel : Nat) (m : List Nat) : (blocks16Go fuel m).length ≤ (m.length + 15) / 16 := by
```

- **Claim:** The splitting makes at most ⌈len/16⌉ blocks.
- **Reads as:** For any fuel, `blocks16Go` of a message of len bytes has at most (len + 15)/16 blocks.
- **Does not say:** that it makes exactly that many (it does when the fuel is enough; only the bound is needed).
- **Rests on:** `omega`, induction on the fuel.

### `Irl.blocksOf_length_le`

```lean
theorem blocksOf_length_le (m : List Nat) : (blocksOf m).length ≤ (m.length + 15) / 16 + 1 := by
```

- **Claim:** A message of B bytes encodes to at most ⌈B/16⌉ + 1 blocks.
- **Reads as:** mac.js's `blocksOf`: the 16-byte blocks and one length block.
- **Does not say:** anything about the bytes' values.
- **Rests on:** `blocks16Go_length_le`, `omega`.

### `Irl.blocksOf_length_16MiB`

```lean
theorem blocksOf_length_16MiB (m : List Nat) (h : m.length ≤ 16777200) : (blocksOf m).length ≤ 2 ^ 20 := by
```

- **Claim:** Messages of up to 16,777,200 bytes encode to at most 2^20 blocks.
- **Reads as:** 16,777,200 = 16·(2^20 − 1): 16 MiB less one block, the length block taking the last place.
- **Does not say:** anything about longer messages.
- **Rests on:** `blocksOf_length_le`, `omega`.

### `Irl.tetelestai_budget_free_bytes`

```lean
theorem tetelestai_budget_free_bytes (m : List Nat) (t : GF128) (hb : ∀ b ∈ m, b < 256) (hm : m.length ≤ 16777200)
    (attacker : List Nat → GF128 → Nat → List Nat × GF128)
    (hbytes : ∀ n, ∀ b ∈ (attacker m t n).1, b < 256)
    (hlen : ∀ n, (attacker m t n).1.length ≤ 16777200)
    (hnew : ∀ n, m ≠ (attacker m t n).1 ∨ (attacker m t n).2 ≠ t) :
    ∀ n, macPadConditional allGF128 allGF128 (blocksF m) t (blocksF (attacker m t n).1) (attacker m t n).2
      ≤ ((2 ^ 20 : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** On real byte messages and the code's own GF(2^128): at most 2^-108, whatever was computed.
- **Reads as:** An attacker that sees a message m of bytes (at most 16,777,200) and its tag t, computes for any number of steps, and sends a different message or tag of at most 16,777,200 bytes, gets it accepted with probability at most 2^20/2^128 over the one-time key and pad, with the code's encoding (`blocksF`, `blocksOf`) and field (`allGF128`).
- **Does not say:** the qualifications of `tetelestai_budget_free` (classical interface, one try, forgery not confidentiality, uniform keys).
- **Rests on:** `mac_pad_security_gcm`, `blocksOf_length_16MiB`, `rat_div_le_div`.

### `Irl.weighted_sum_le`

```lean
theorem weighted_sum_le (B : Rat) (l : List (Rat × Rat)) (h : ∀ x ∈ l, 0 ≤ x.1 ∧ x.2 ≤ B) :
    (l.map (fun x => x.1 * x.2)).sum ≤ (l.map (fun x => x.1)).sum * B := by
```

- **Claim:** A weighted sum of numbers each at most B, weights at least 0, is at most the weights' sum times B.
- **Reads as:** The averaging step, over the rationals.
- **Does not say:** anything about probability by itself.
- **Rests on:** `Rat.mul_nonneg`, `grind`, induction on the list.

### `Irl.tetelestai_randomized_budget_free`

```lean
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
```

- **Claim:** A coin-tossing attacker does no better.
- **Reads as:** A finite mix of deterministic attackers, the c-th chosen with probability w_c (weights at least 0, summing to 1), each a function of the step count with the seen message and tag fixed: the average chance of an accepted forgery is at most Lmax/2^128 after any number of steps. The outside reading of 2 December asked for this averaging to be proved rather than said.
- **Does not say:** anything about coins correlated with the key or pad (they are independent here: the attacker never sees the key); infinite mixes (any real attacker's coins are finitely many per run).
- **Rests on:** `weighted_sum_le`, `tetelestai_budget_free`.

### `Irl.physical_budget_general`

```lean
theorem physical_budget_general (A M t h : Nat) (hA : A ≤ 2 ^ 266) (hM : M ≤ 10 ^ 55) (ht : t ≤ 436 * 10 ^ 15)
    (hh : planckH ≤ h) :
    2 * (A * A) * (4 * (M * lightSpeed ^ 2) * t) * 10 ^ 42 < 2 ^ 1000 * h := by
```

- **Claim:** The physical budget for any parameters up to the stated limits.
- **Reads as:** For any atom count A ≤ 2^266, mass M ≤ 10^55 kg a universe, duration t ≤ 4.36e17 s and h at least Planck's constant, 2·A·A·4·(M c²)·t < 2^1000·h (with h in units of 1e-42 J s): the modelled budget stays under 2^1000 throughout, not only at the fixed constants. The outside reading of 2 December asked for this.
- **Does not say:** what `physical_budget_holds` doesn't say.
- **Rests on:** `physical_budget_holds`, `Nat.mul_le_mul`, no axioms.

## Irl/Tries.lean

Many tries (docs/tetelestai.md, "Many tries"): every forgery a forger tries in a side's life, counted together; asked for by the outside reading of 2 December. Notes corrected after the reading of 3 December (the adaptive reduction, now proved in Irl/Interactive.lean; the union bound across keys needs no independence).

### `Irl.filter_or_length_le`

```lean
theorem filter_or_length_le (p q : F → Bool) (l : List F) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
```

- **Claim:** Keeping what passes p or q keeps at most what passes p plus what passes q.
- **Reads as:** The union bound, for counts over a list.
- **Does not say:** anything about probability by itself.
- **Rests on:** case analysis, `omega`.

### `Irl.many_tries_count`

```lean
theorem many_tries_count (keys : List F) (hpw : PairwiseNeq keys) (tries : List (List F × List F × F))
    (hdiff : ∀ a ∈ tries, (a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0) :
    (keys.filter (anyFits tries)).length ≤ (tries.map tryWeight).sum := by
```

- **Claim:** The keys under which some try fits number at most the tries' block counts added up.
- **Reads as:** Each try fits at most max(L, L') keys (`mac_offset_root_bound`); the keys some try fits are the union of those, so at most the sum.
- **Does not say:** anything about how the tries were chosen: they may be anything; `interactive_eq_path` shows an interactive forger's are its all-refusal path.
- **Rests on:** `mac_offset_root_bound`, `filter_or_length_le`, `pairwiseNeq_filter`, induction on the tries.

### `Irl.mac_many_tries`

```lean
theorem mac_many_tries (keys : List F) (hpw : PairwiseNeq keys) (hn : 0 < keys.length)
    (tries : List (List F × List F × F))
    (hdiff : ∀ a ∈ tries, (a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0) :
    manyTriesProbability keys tries ≤ (((tries.map tryWeight).sum : Nat) : Rat) / (keys.length : Rat) := by
```

- **Claim:** Many tries: with k uniform, the chance that any try is accepted is at most Σ max(Lᵢ, Lᵢ')/|keys|.
- **Reads as:** The count of `many_tries_count` over the number of keys. With k uniform given everything the forger saw (IRL-011: the tags say nothing about k), this is the chance that any of the forger's tries is accepted.
- **Does not say:** anything about tries off the sender's grid (refused before a tag is checked, pad.js) or at bytes the forger knows nothing of (chance 1/2^128 each, argued in words); that k is uniform and secret (the key book's randomness).
- **Rests on:** `many_tries_count`, `rat_div_le_div`.

### `Irl.sum_weights_le`

```lean
theorem sum_weights_le (Lmax : Nat) (tries : List (List F × List F × F)) (h : ∀ a ∈ tries, tryWeight a ≤ Lmax) :
    (tries.map tryWeight).sum ≤ tries.length * Lmax := by
```

- **Claim:** Block counts each at most Lmax add up to at most (number of tries)·Lmax.
- **Reads as:** Arithmetic.
- **Does not say:** anything else.
- **Rests on:** induction, `omega`.

### `Irl.mac_many_tries_gf128`

```lean
theorem mac_many_tries_gf128 (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (tries : List (List F × List F × F)) (Lmax : Nat)
    (hdiff : ∀ a ∈ tries, (a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0)
    (hlen : ∀ a ∈ tries, tryWeight a ≤ Lmax) :
    manyTriesProbability keys tries ≤ ((tries.length * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** Over GF(2^128): Q tries of at most Lmax blocks, any of them accepted with chance at most Q·Lmax/2^128.
- **Reads as:** `mac_many_tries` with 2^128 keys and every try at most Lmax blocks.
- **Does not say:** anything beyond `mac_many_tries`.
- **Rests on:** `mac_many_tries`, `sum_weights_le`.

### `Irl.mac_side_life`

```lean
theorem mac_side_life (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (attacker : Nat → List F × List F × F) (Q Lmax : Nat) (hQ : Q ≤ 2 ^ 16)
    (hdiff : ∀ i, i < Q → ((attacker i).1.length = (attacker i).2.1.length ∧ (attacker i).1 ≠ (attacker i).2.1)
      ∨ coeff (attacker i).2.1.reverse 0 ≠ coeff (attacker i).1.reverse 0 ∨ (attacker i).2.2 ≠ 0)
    (hlen : ∀ i, i < Q → tryWeight (attacker i) ≤ Lmax) :
    manyTriesProbability keys ((List.range Q).map attacker) ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** A side's whole life, along a forger's all-refusal path, up to 2^16 tries: at most 2^16·Lmax/2^128 = Lmax/2^112.
- **Reads as:** The forger's tries are given as `attacker i`, its try after i refusals; that every interactive forger in the rejection-only interface reduces to this for its first success is `interactive_eq_path` (and `mac_interactive_side_life` states the bound for it). The book retires a side after 2^16 failures (Q ≤ 2^16). This replaces the words-only 2^16·L/(2^128 − 2^16·L) the docs gave before, and is sharper.
- **Does not say:** anything about many keys together (the union bound adds per-key bounds without independence, `union_bound`; each per-key bound needs the key's randomness and secrecy); that the cap is enforced across sessions and restores (the code's); side channels; a quantum interface to the MAC.
- **Rests on:** `mac_many_tries_gf128`.

## Irl/Knightian.lean

The Knightian cloak (docs/tetelestai.md, "Risk, Knightian uncertainty and counts"): probability only where the key book controls it, "for all" for everything else. Notes corrected after the reading of 3 December (the bounds rest on more than the dice: docs/tetelestai.md, "What the bounds rest on"); the guard added.

### `Irl.sf_add_right_cancel`

```lean
theorem sf_add_right_cancel (a b w : F) (h : a + w = b + w) : a = b := by
```

- **Claim:** a + w = b + w gives a = b.
- **Reads as:** Cancellation on the right, from the field's commutativity and left cancellation.
- **Does not say:** anything else.
- **Rests on:** `SimpleField.add_comm`, `sf_add_left_cancel`.

### `Irl.pairwiseNeq_map_add`

```lean
theorem pairwiseNeq_map_add (w : F) (keys : List F) (h : PairwiseNeq keys) :
    PairwiseNeq (keys.map (fun u => u + w)) := by
```

- **Claim:** Adding a fixed w to every key keeps the keys distinct.
- **Reads as:** The map u ↦ u + w is one-to-one, so the 2^128 sums are 2^128 different keys.
- **Does not say:** anything about which w.
- **Rests on:** `sf_add_right_cancel`, induction on the keys.

### `Irl.knightian_cloak_mac`

```lean
theorem knightian_cloak_mac (keys pads : List F) (hk : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (w : F)
    (bs bs' : List F) (t t' : F)
    (hdiff : (bs.length = bs'.length ∧ bs ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff bs.reverse 0 ∨ t' ≠ t) :
    macPadConditional (keys.map (fun u => u + w)) pads bs t bs' t'
      ≤ ((max bs.length bs'.length : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** The cloak, one forgery: key u + w, u uniform, w independent of u with no distribution: at most max(L, L')/2^128.
- **Reads as:** `mac_pad_security_gf128` on the keys u + w, which are the 2^128 keys again. In GF(2^128) + is XOR: the field form of IRL-005's mixing.
- **Does not say:** anything when w depends on u (`knightian_cloak_needs_independence`); that some source is uniform and secret from the forger's side (the key book's randomness); the other conditions the bounds rest on (docs/tetelestai.md, "What the bounds rest on").
- **Rests on:** `mac_pad_security_gf128`, `pairwiseNeq_map_add`.

### `Irl.knightian_side_life`

```lean
theorem knightian_side_life (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128) (w : F)
    (attacker : Nat → List F × List F × F) (Q Lmax : Nat) (hQ : Q ≤ 2 ^ 16)
    (hdiff : ∀ i, i < Q → ((attacker i).1.length = (attacker i).2.1.length ∧ (attacker i).1 ≠ (attacker i).2.1)
      ∨ coeff (attacker i).2.1.reverse 0 ≠ coeff (attacker i).1.reverse 0 ∨ (attacker i).2.2 ≠ 0)
    (hlen : ∀ i, i < Q → tryWeight (attacker i) ≤ Lmax) :
    manyTriesProbability (keys.map (fun u => u + w)) ((List.range Q).map attacker)
      ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** The cloak, a side's whole life: any w independent of u, the forger's all-refusal path up to 2^16 tries: at most 2^16·Lmax/2^128.
- **Reads as:** `mac_side_life` on the keys u + w.
- **Does not say:** what `knightian_cloak_mac` and `mac_side_life` don't.
- **Rests on:** `mac_side_life`, `pairwiseNeq_map_add`.

### `Irl.sf_add_sub_cancel`

```lean
theorem sf_add_sub_cancel (a b : F) : b + (a + -b) = a := by
```

- **Claim:** b + (a + −b) = a.
- **Reads as:** Field arithmetic.
- **Does not say:** anything else.
- **Rests on:** the field's associativity, commutativity, negation and zero.

### `Irl.knightian_cloak_needs_independence`

```lean
theorem knightian_cloak_needs_independence (keys : List F) (hn : 0 < keys.length) (bs bs' : List F) :
    macForgeryProbability (keys.map (fun u => u + -u)) bs bs' (hornerFold 0 0 bs' + -(hornerFold 0 0 bs)) = 1 := by
```

- **Claim:** The guard: if w depends on u (w = −u), every key is 0 and a forgery made for it passes with probability 1.
- **Reads as:** For any nonempty key list and any messages bs, bs': with the keys u + (−u), the forgery with tag change h_0(bs') − h_0(bs) fits every key. Asked for by the outside reading of 3 December, to show the cloak's independence condition can't be removed.
- **Does not say:** anything about weaker dependence than w = −u.
- **Rests on:** `sf_add_sub_cancel`, `SimpleField.add_neg`, `Rat.mul_inv_cancel`.

## Irl/Interactive.lean

The interactive forger reduced to its all-refusal path, and the union bound with no independence (the reading of 3 December, priorities 1 and 5).

### `Irl.union_bound_count`

```lean
theorem union_bound_count (Ω : List F) (events : List (F → Bool)) :
    (Ω.filter (fun x => events.any (fun e => e x))).length ≤ (events.map (fun e => (Ω.filter e).length)).sum := by
```

- **Claim:** The union bound, in counts: elements where some event holds number at most the events' counts added up.
- **Reads as:** For any finite list and any list of events (Boolean tests), with nothing assumed about how the events relate.
- **Does not say:** anything about independence; it needs none.
- **Rests on:** `filter_or_length_le`, induction on the events.

### `Irl.union_bound`

```lean
theorem union_bound (Ω : List F) (hn : 0 < Ω.length) (events : List (F → Bool)) :
    ((Ω.filter (fun x => events.any (fun e => e x))).length : Rat) / (Ω.length : Rat)
      ≤ (((events.map (fun e => (Ω.filter e).length)).sum : Nat) : Rat) / (Ω.length : Rat) := by
```

- **Claim:** The union bound, in chances: P(some event) ≤ Σ count(event i)/|Ω|.
- **Reads as:** `union_bound_count` over a uniform finite space. Across version 1's keys: the chance of any success is at most the sum of the per-key bounds, independence or not.
- **Does not say:** that each per-key bound holds: that rests on each key's randomness and secrecy under what the forger saw.
- **Rests on:** `union_bound_count`, `rat_div_le_div`.

### `Irl.eq_replicate_of_not_any`

```lean
theorem eq_replicate_of_not_any (l : List Bool) (h : l.any id = false) : l = List.replicate l.length false := by
```

- **Claim:** A list of answers none of which is "accepted" is all refusals.
- **Reads as:** List fact.
- **Does not say:** anything else.
- **Rests on:** induction.

### `Irl.answers_length`

```lean
theorem answers_length (forger : List Bool → List F × List F × F) (k : F) (n : Nat) :
    (answers forger k n).length = n := by
```

- **Claim:** A run of n tries has n answers.
- **Reads as:** Definition unfolding.
- **Does not say:** anything else.
- **Rests on:** induction.

### `Irl.interactive_eq_path`

```lean
theorem interactive_eq_path (forger : List Bool → List F × List F × F) (k : F) (Q : Nat) :
    (answers forger k Q).any id = anyFits (refusalPath forger Q) k := by
```

- **Claim:** The reduction: for every key, some try in an interactive run is accepted exactly when some try on the forger's all-refusal path fits that key.
- **Reads as:** The forger is a function from the answers so far to its next try; until the first success every answer is false, so the history is false, false, …, and the try is the path's. The outside reading of 3 December asked for this to be proved rather than argued.
- **Does not say:** anything about observations other than accepted or refused (timing, different errors, rolled-back state); a forger's coins (fix them first; mixes are averaged as in `tetelestai_randomized_budget_free`).
- **Rests on:** `eq_replicate_of_not_any`, `answers_length`, induction on the tries.

### `Irl.interactive_eq_many_tries`

```lean
theorem interactive_eq_many_tries (keys : List F) (forger : List Bool → List F × List F × F) (Q : Nat) :
    interactiveProbability keys forger Q = manyTriesProbability keys (refusalPath forger Q) := by
```

- **Claim:** The interactive forger's chance of any acceptance equals the many-tries chance of its all-refusal path.
- **Reads as:** `interactive_eq_path` for every key, so the two filters are the same.
- **Does not say:** anything beyond `interactive_eq_path`.
- **Rests on:** `interactive_eq_path`.

### `Irl.mac_interactive_side_life`

```lean
theorem mac_interactive_side_life (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (forger : List Bool → List F × List F × F) (Q Lmax : Nat) (hQ : Q ≤ 2 ^ 16)
    (hdiff : ∀ i, i < Q → ((forger (List.replicate i false)).1.length = (forger (List.replicate i false)).2.1.length
        ∧ (forger (List.replicate i false)).1 ≠ (forger (List.replicate i false)).2.1)
      ∨ coeff (forger (List.replicate i false)).2.1.reverse 0 ≠ coeff (forger (List.replicate i false)).1.reverse 0
      ∨ (forger (List.replicate i false)).2.2 ≠ 0)
    (hlen : ∀ i, i < Q → tryWeight (forger (List.replicate i false)) ≤ Lmax) :
    interactiveProbability keys forger Q ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** Any interactive forger, up to 2^16 tries of at most Lmax blocks: accepted at all with chance at most 2^16·Lmax/2^128.
- **Reads as:** `mac_side_life` for the all-refusal path, through `interactive_eq_many_tries`.
- **Does not say:** what `interactive_eq_path` and `mac_side_life` don't; that the cap is counted once across every session, device and restart (the code's).
- **Rests on:** `interactive_eq_many_tries`, `mac_side_life`.

### `Irl.mac_randomized_interactive_side_life`

```lean
theorem mac_randomized_interactive_side_life (keys : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (coins : List (Rat × (List Bool → List F × List F × F))) (Q Lmax : Nat) (hQ : Q ≤ 2 ^ 16)
    (hw : ∀ c ∈ coins, 0 ≤ c.1) (hsum : (coins.map (fun c => c.1)).sum = 1)
    (hdiff : ∀ c ∈ coins, ∀ i, i < Q →
      ((c.2 (List.replicate i false)).1.length = (c.2 (List.replicate i false)).2.1.length
        ∧ (c.2 (List.replicate i false)).1 ≠ (c.2 (List.replicate i false)).2.1)
      ∨ coeff (c.2 (List.replicate i false)).2.1.reverse 0 ≠ coeff (c.2 (List.replicate i false)).1.reverse 0
      ∨ (c.2 (List.replicate i false)).2.2 ≠ 0)
    (hlen : ∀ c ∈ coins, ∀ i, i < Q → tryWeight (c.2 (List.replicate i false)) ≤ Lmax) :
    (coins.map (fun c => c.1 * interactiveProbability keys c.2 Q)).sum
      ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** A forger that sees each answer and also tosses coins, up to 2^16 tries of at most Lmax blocks: its chance of any try being accepted, averaged over its coins, is at most 2^16·Lmax/2^128.
- **Reads as:** The coin-tossing forger is given as a finite list of (weight, deterministic interactive forger), one per outcome of its coins, weights at least 0 and summing to 1. The left side is the chance over coins and key together, written as the weighted sum of each outcome's chance over the key: that is where the coins being independent of the key enters. Each outcome is bounded by `mac_interactive_side_life`, and `weighted_sum_le` averages them.
- **Does not say:** anything about coins that depend on the key (they would make the forger a different function of k, outside the model); coins with infinitely many outcomes (a finite mix only, which covers any forger with a bounded number of coin flips); what `mac_interactive_side_life` doesn't.
- **Rests on:** `weighted_sum_le`, `mac_interactive_side_life`.

## Irl/Transcript.lean

Honest tags and tries together: conditional secrecy across honest tags, joined to the lifetime bound (the reading of 3 December on the coin-tossing forger, its first priority).

### `Irl.padLists_length`

```lean
theorem padLists_length {α : Type} (pads : List α) (n : Nat) : (padLists pads n).length = pads.length ^ n := by
```

- **Claim:** There are |pads|^n lists of n pads.
- **Reads as:** `padLists pads n` is every list of n pads, each drawn from `pads` on its own (the same as formal/targets' `OP011.padVectors`).
- **Does not say:** anything about the pads' distribution: that each list is equally likely is the uniform draw, C18.
- **Rests on:** core list lemmas, `sum_map_const`.

### `Irl.count_flatMap`

```lean
theorem count_flatMap {α β γ : Type} (A : List α) (B : List β) (f : α → β → γ) (p : γ → Bool) :
    ((A.flatMap (fun a => B.map (f a))).filter p).length = (A.map (fun a => (B.filter (fun b => p (f a b))).length)).sum := by
```

- **Claim:** Counting the filtered pairs of a product one first element at a time.
- **Reads as:** A finite Fubini for counts: the elements of A × B (built by `flatMap`) that pass p number Σ_a |{b : p (f a b)}|.
- **Does not say:** nothing beyond the count.
- **Rests on:** core list lemmas.

### `Irl.sum_comm`

```lean
theorem sum_comm {α β : Type} (A : List α) (B : List β) (f : α → β → Nat) :
    (A.map (fun a => (B.map (fun b => f a b)).sum)).sum = (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
```

- **Claim:** A double sum of naturals in either order is the same.
- **Reads as:** Finite Fubini for sums over two lists.
- **Does not say:** nothing beyond the sum.
- **Rests on:** `sum_map_add`, `sum_map_const`.

### `Irl.sum_shift`

```lean
theorem sum_shift (pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (h : F) (g : F → Nat) :
    (pads.map (fun r => g (h + r))).sum = (pads.map g).sum := by
```

- **Claim:** Over a duplicate-free list holding every element of F, Σ_r g(h + r) = Σ_t g(t).
- **Reads as:** Adding a known value h to a uniform pad gives a uniform value: the map r ↦ h + r permutes the pads. This is the one place the pads' completeness is used, and where an honest tag stops carrying information about k.
- **Does not say:** anything when the pads are not all of F, or have duplicates.
- **Rests on:** `pairwiseNeq_map_add`, `List.perm_ext_iff_of_nodup`, `List.Perm.sum_nat`.

### `Irl.adaptive_tags_hide_key`

```lean
theorem adaptive_tags_hide_key (pads : List F) (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads)
    (next : List F → List F) (k : F) (n : Nat) :
    ∀ (seen tags : List F), tags.length = n →
      ((padLists pads n).filter (fun rs => decide (adaptiveTags next k seen rs = seen ++ tags))).length = 1 := by
```

- **Claim:** With each statement chosen from the tags before it, for every key and every list of n tags, exactly one list of n pads gives those tags.
- **Reads as:** IRL-011 with the statements chosen adaptively: `next seen` is the statement asked for after seeing `seen`. Exactly one pad list per (key, tags) means, with pads uniform, P(T = t | K = k) = 1/|pads|^n for every k, so P(K = k | T = t) = P(K = k): the reading's statement, in counts.
- **Does not say:** anything about tries or refusals (a refusal does tell something about k; `transcript_count` counts it); pads reused, or not uniform.
- **Rests on:** `count_flatMap`, `adaptiveTags_prefix`, `sum_map_ite`, `pads_one`.

### `Irl.try_fits_le`

```lean
theorem try_fits_le (keys : List F) (hpw : PairwiseNeq keys) (a : List F × List F × F) (Lmax : Nat)
    (hd : (a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0)
    (hl : tryWeight a ≤ Lmax) :
    (keys.filter (macFits a.1 a.2.1 a.2.2)).length ≤ Lmax := by
```

- **Claim:** A try that is a new forgery of at most Lmax blocks fits at most Lmax keys.
- **Reads as:** The root bound for one try, in the form the count uses.
- **Does not say:** what `mac_offset_root_bound` doesn't.
- **Rests on:** `mac_offset_root_bound`, `pairwiseNeq_filter`.

### `Irl.transcript_count`

```lean
theorem transcript_count (keys pads : List F) (hpw : PairwiseNeq keys) (hp : PairwiseNeq pads)
    (hall : ∀ x : F, x ∈ pads) (forger : List F → List Bool → Move F) (Q Lmax : Nat)
    (hmove : ∀ tags ans a, forger tags ans = .inr a →
      ((a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0)
        ∧ tryWeight a ≤ Lmax) (n : Nat) :
    ∀ (tags : List F) (ans : List Bool), ans.length ≤ Q →
      (keys.map (fun k => ((padLists pads n).filter (runAccepted forger k Q n tags ans)).length)).sum
        ≤ pads.length ^ n * ((Q - ans.length) * Lmax) := by
```

- **Claim:** With honest statements and tries interleaved as the forger likes, the pairs (k, rs) under which some try is accepted number at most |pads|^n · (Q − failures so far) · Lmax.
- **Reads as:** The forger is a function of the tags and refusals so far; each step either asks for an honest statement (its tag is hash_k(bs) plus the next pad) or sends a try, checked while fewer than Q have failed. By induction on the steps: an honest step re-indexes each key's pads by its tag (`sum_shift`) and swaps the sums (`sum_comm`), so the tag costs nothing; a try is charged the at most Lmax keys it fits (`try_fits_le`), and the run goes on with one more refusal.
- **Does not say:** that the forger's try names the statement whose pad it moves, or that tries off the sender's grid are refused (both pad.js's, tested); observations other than tags and accepted or refused.
- **Rests on:** `count_flatMap`, `padLists_length`, `sum_shift`, `sum_comm`, `sum_map_le`, `sum_map_mono`, `sum_map_ite`, `try_fits_le`.

### `Irl.mac_transcript_side_life`

```lean
theorem mac_transcript_side_life (keys pads : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (forger : List F → List Bool → Move F) (Q Lmax n : Nat)
    (hQ : Q ≤ 2 ^ 16)
    (hmove : ∀ tags ans a, forger tags ans = .inr a →
      ((a.1.length = a.2.1.length ∧ a.1 ≠ a.2.1) ∨ coeff a.2.1.reverse 0 ≠ coeff a.1.reverse 0 ∨ a.2.2 ≠ 0)
        ∧ tryWeight a ≤ Lmax) :
    transcriptProbability keys pads forger Q n ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** Honest tags and tries interleaved and adapted as the forger likes, any number of honest statements, at most Q ≤ 2^16 failures: some try is accepted with probability at most 2^16·Lmax/2^128.
- **Reads as:** The probability is over the explicit joint space `jointSpace keys pads n`, every (key, pad list) pair once: the experiment itself, not a weighted expression. Independence of key and pads is in that space being a product. The bound is the same as with no honest tags (`mac_interactive_side_life`): the tags add nothing.
- **Does not say:** coins of the forger's own (a coin-tossing forger is a mix of these, averaged as in `mac_randomized_interactive_side_life`); what `transcript_count` doesn't; that the cap is counted once across every session, device and restart (the code's).
- **Rests on:** `transcript_count`, `padLists_length`, `count_flatMap`, `rat_div_le_div`, `rat_mul_div_mul_cancel`.

## Irl/Compose.lean

Known and unknown messages, composed: tries at positions the forger has seen and at positions it hasn't, with honest statements, in one experiment (the readings of 2 and 3 December).

### `Irl.count_at`

```lean
theorem count_at {α : Type} (pads : List α) (q : α → Bool) (hq : (pads.filter q).length = 1) :
    ∀ (m d : Nat), d < m → ((padLists pads m).filter (atIs q d)).length * pads.length = pads.length ^ m := by
```

- **Claim:** If exactly one pad passes q, the lists of m pads whose place d passes q number |pads|^(m−1), for d < m (as count · |pads| = |pads|^m).
- **Reads as:** One place of a uniform pad list is uniform: the counting fact behind a try at a position the forger has never seen.
- **Does not say:** anything when more or fewer than one pad passes q.
- **Rests on:** `count_flatMap`, `sum_map_ite`, `sum_map_const`, `padLists_length`.

### `Irl.count_at_none`

```lean
theorem count_at_none {α : Type} (pads : List α) (q : α → Bool) (m d : Nat) (hd : m ≤ d) :
    ((padLists pads m).filter (atIs q d)).length = 0 := by
```

- **Claim:** Past the end of the lists (d ≥ m), no list's place d passes.
- **Reads as:** A try at a position past the book's end is never accepted.
- **Does not say:** nothing beyond the count.
- **Rests on:** `padLists_mem_length`.

### `Irl.seen_fits_le`

```lean
theorem seen_fits_le (keys : List F) (hpw : PairwiseNeq keys) (m bs' : List F) (tp t' : F) (Lmax : Nat)
    (hd : (m.length = bs'.length ∧ m ≠ bs') ∨ coeff bs'.reverse 0 ≠ coeff m.reverse 0 ∨ t' + -tp ≠ 0)
    (hl : max m.length bs'.length ≤ Lmax) :
    (keys.filter (fun k => decide (hornerFold k 0 bs' + (tp + -(hornerFold k 0 m)) = t'))).length ≤ Lmax := by
```

- **Claim:** A try at a used position, new against that position's statement and tag, fits at most Lmax keys.
- **Reads as:** With the position's pad r_p = t_p − hash_k(m_p), the check hash_k(m′) + r_p = t′ is hash_k(m′) = hash_k(m_p) + (t′ − t_p) (`pad_shift_inv`), and the root bound applies.
- **Does not say:** what `mac_offset_root_bound` doesn't.
- **Rests on:** `pad_shift_inv`, `mac_offset_root_bound`, `pairwiseNeq_filter`.

### `Irl.mixed_count`

```lean
theorem mixed_count (keys pads : List F) (hpw : PairwiseNeq keys) (hp : PairwiseNeq pads)
    (hall : ∀ x : F, x ∈ pads) (hkp : keys.length ≤ pads.length)
    (forger : List (List F) → List F → List Bool → MixedMove F) (Q Lmax : Nat) (hL : 1 ≤ Lmax)
    (hmove : ∀ stmts tags ans p bs' t', forger stmts tags ans = .inr (p, bs', t') → p < tags.length →
      (((stmts.getD p []).length = bs'.length ∧ stmts.getD p [] ≠ bs')
          ∨ coeff bs'.reverse 0 ≠ coeff (stmts.getD p []).reverse 0 ∨ t' + -(tags.getD p 0) ≠ 0)
        ∧ max (stmts.getD p []).length bs'.length ≤ Lmax) (n : Nat) :
    ∀ (m : Nat) (stmts : List (List F)) (tags : List F) (ans : List Bool), ans.length ≤ Q →
      (keys.map (fun k => ((padLists pads m).filter (runMixed forger k Q n stmts tags ans)).length)).sum
        ≤ pads.length ^ m * ((Q - ans.length) * Lmax) := by
```

- **Claim:** Honest statements and tries at seen or unseen positions, in any order and adapted as the forger likes: the pairs (k, rs) under which some try is accepted number at most |pads|^m · (Q − failures so far) · Lmax.
- **Reads as:** By induction on the steps. A statement takes the next position's pad and is re-indexed by its tag (`sum_shift`, `sum_comm`). A try at a seen position is charged the at most Lmax keys it fits, for every pad list. A try at an unseen position is charged |pads|^(m−1) pad lists for each key (`count_at`), at most |pads|^m in all since there are no more keys than pads, and at most |pads|^m·Lmax since Lmax ≥ 1. The pad of an unseen position stays one variable of the space: a later statement there re-indexes the same pad, so a refused unknown try is charged once and never assumed to say nothing.
- **Does not say:** tries off the sender's grid; positions whose pad the forger learned some other way; observations other than tags and refusals.
- **Rests on:** `count_flatMap`, `padLists_length`, `sum_shift`, `sum_comm`, `sum_map_le`, `sum_map_mono`, `sum_map_add`, `sum_map_ite`, `seen_fits_le`, `count_at`, `count_at_none`, `filter_or_length_le`.

### `Irl.mac_mixed_side_life`

```lean
theorem mac_mixed_side_life (keys pads : List F) (hpw : PairwiseNeq keys) (hsize : keys.length = 2 ^ 128)
    (hp : PairwiseNeq pads) (hall : ∀ x : F, x ∈ pads) (hpsize : pads.length = 2 ^ 128)
    (forger : List (List F) → List F → List Bool → MixedMove F) (Q Lmax n m : Nat) (hQ : Q ≤ 2 ^ 16) (hL : 1 ≤ Lmax)
    (hmove : ∀ stmts tags ans p bs' t', forger stmts tags ans = .inr (p, bs', t') → p < tags.length →
      (((stmts.getD p []).length = bs'.length ∧ stmts.getD p [] ≠ bs')
          ∨ coeff bs'.reverse 0 ≠ coeff (stmts.getD p []).reverse 0 ∨ t' + -(tags.getD p 0) ≠ 0)
        ∧ max (stmts.getD p []).length bs'.length ≤ Lmax) :
    mixedProbability keys pads forger Q n m ≤ ((2 ^ 16 * Lmax : Nat) : Rat) / ((2 ^ 128 : Nat) : Rat) := by
```

- **Claim:** Over GF(2^128) (2^128 keys, 2^128 pads), known and unknown tries mixed with honest statements as the forger likes, Q ≤ 2^16 failures: some try is accepted with probability at most 2^16·Lmax/2^128.
- **Reads as:** The probability is over the explicit joint space of keys and pad lists (`jointSpace`). The same bound as for known tries alone: an unknown try costs at most what a known one does.
- **Does not say:** what `mixed_count` doesn't; coins of the forger's own (a mix, as in `mac_randomized_interactive_side_life`); that the cap is counted once across every session, device and restart (the code's).
- **Rests on:** `mixed_count`, `padLists_length`, `count_flatMap`, `rat_div_le_div`, `rat_mul_div_mul_cancel`.
