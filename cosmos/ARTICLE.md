# The horizon, numbered

*By @lovebeing, founder of [IRL](https://irl.ing). 28 November 2026 (UTC). First published at
[irl.ing/blog/the-horizon-numbered](https://irl.ing/blog/the-horizon-numbered/); the proofs it describes are in this
repository, in `cosmos/`, with their audit in [`AUDIT.md`](AUDIT.md).*

The part of the universe we can ever reach has an edge, and physics gives that edge a count. We put the count, and five more statements, into Lean, a proof checker. Given the measured values, it checks the count, the ratio and the bound. It doesn’t check the physics that supplies the values, and it doesn’t check the reading.

## Why this follows “Finished and numbered”

[The last post](https://irl.ing/blog/finished-and-numbered/) read two lines, “It is finished” (John 19:30) and “the very hairs of your head are all numbered” (Luke 12:7), as a claim about security: a guarantee that is an exact count of every case, which no amount of computing changes. This post asks the same of the universe. Is there a count at its edge? And can a finished history mean anything a proof can check?

The readings stay readings. Nothing below is evidence for them, and nothing in Lean is about them.

## The count at the horizon

If dark energy is a constant, written Λ, there is a horizon: light sent from beyond a distance of √(3/Λ) will never reach us, however long we wait. For the measured Λ that is about 17.5 billion light years. Today’s horizon is a little closer and grows toward that size as matter thins out; Egan and Lineweaver’s count for it, 2.6 × 10^122, is in the same window as the count below. Gary Gibbons and Stephen Hawking showed in 1977 that such a horizon has an entropy, its area divided by four times the Planck length squared. The area is 4π(3/Λ), so the count is 3π/(Λ·l_P^2).

With the Planck satellite’s 2018 measurement of Λ, that comes to 3.31 × 10^122 nats, about 4.77 × 10^122 bits. Lean proves that for every value of Λ and of the Planck length in their measured ranges, the count lies between 10^122 and 10^123.

## The pixel

Chas Egan and Charles Lineweaver added up the entropy of everything we know of in 2010, and found supermassive black holes carry most of it: about 1.2 × 10^103 (in units of Boltzmann’s constant) inside today’s horizon, and 3.1 × 10^104 in the whole observable universe, a larger region. Either way it is less than 10^105. Lean proves that this fills under 10^−17 of the horizon’s count. With the measured values the share is between about 10^−20 and 10^−18.

## All of it, at nuclear scale

All the mass-energy inside the horizon is about 1.6 × 10^53 kg, and in the observable universe about 3.0 × 10^54 kg, every component counted. The Planck density, a scale made from the gravitational constant, Planck’s constant and the speed of light, is 5.15 × 10^96 kg per cubic metre. At that density a ball of radius 10^−14 m, ten femtometres, about the size of a large atomic nucleus, holds 2.16 × 10^55 kg. Lean proves the mass fits.

This doesn’t say the Planck density is a maximum. It is a scale, and nothing established says matter can’t be denser. Nor does it say the universe was ever in such a ball.

## Capacity, and the bridge to Tetelestai

One theorem needs no physics at all: a finite set of states can’t hold more distinguishable messages than it has states, for every way of encoding them. Nothing is assumed about how the encoding is computed, how fast, or by whom.

That is the same shape of proof as Tetelestai’s forgery bound, which counts the keys a forged tag could fit: a count over a finite set, for every function. It is an analogy of shape. Neither proof is derived from the other.

To read it as “no process can store more than the horizon’s count” takes one more step, which is physics: that a region bounded by the horizon has at most that many distinguishable states. That is the holographic bound (Gerard ’t Hooft, 1993; Leonard Susskind, 1995; Raphael Bousso’s general form, 1999). It is a conjecture, well supported and unproved in general, and our audit names it as a hypothesis.

## Stillness, and one moment

- **No still medium.** Given Friedmann’s equation for how the universe’s scale accelerates, with no cosmological constant, matter can’t sit still: its own gravity sets it moving. With a constant, it can stand still only when the constant exactly balances the matter, which is Einstein’s static universe of 1917. That the balance is unstable (Eddington, 1930) needs the dynamics, and isn’t proved here.
- **Finished.** For a reversible flow, one that runs backwards as well as forwards, the state at any one moment fixes the whole history, and two histories that agree once agree always. This is modest. It says a reversible history is one object. Reversible is more than deterministic, and whether the world’s evolution is reversible across a horizon is an open question in physics. It doesn’t prove the world is reversible, and it doesn’t prove that all times exist at once.

Reading the stillness as Psalm 46:10, “Be still, and know”, is our founder’s reading, not a result.

## The numbers, checked against their sources

The physics enters Lean only as one structure of measured values, each an interval. Every theorem says “given these”. Before any proof we checked each value against its source.

| Value | Source | Range in Lean |
|---|---|---|
| Λ | Planck 2018: about 1.09 × 10^−52 per square metre. The local measurement of the expansion rate (SH0ES, 2022), with Planck’s matter density, gives about 1.28 × 10^−52 | 1.0 to 1.4 × 10^−52 |
| Planck length squared | CODATA 2022: 2.61228 × 10^−70 m^2 | 2.61 to 2.62 × 10^−70 |
| Entropy of the contents | Egan and Lineweaver 2010 | at most 10^105 |
| Mass-energy of the contents | Planck 2018, critical density times volume | at most 10^55 kg |
| Planck density | CODATA 2022: 5.1548 × 10^96 kg/m^3 | at least 5.1 × 10^96 |

The range for Λ was widened at the top so it covers both sides of the disagreement about the expansion rate. The count stays between 10^122 and 10^123 for any Λ from about 0.46 to 2.3 × 10^−52, so the disagreement doesn’t touch it. Whether dark energy is constant at all is being tested: the DESI survey’s 2025 results prefer dark energy that changes over time, at 2.8 to 4.2 standard deviations when supernovae are included. If it changes, the horizon is not the one this count is about.

## How it was checked

The proofs are in Lean 4.35.0 on Mathlib, the community’s library of formal mathematics, in their own package, apart from the Tetelestai proofs. No theorem uses `sorry`, an axiom of our own, or a step the kernel takes on trust. Each rests only on Lean’s three standard axioms.

Six checkers replay the ten named theorems with everything they depend on, through Mathlib down to Lean’s core: 15,551 declarations, 23 of them ours. They are Lean’s kernel twice (once in its paranoid mode) and four separate implementations of it: con-leche, con-ron, nanoda and lean4lean. They don’t replay the whole of what the imports load, 300,164 declarations, most of which these proofs never use: one of the checkers needed more than the 15 GB of memory we ran it with.

An audit quotes every statement and says, in plain words, what it says and what it doesn’t. It was read first by the same work that wrote the proofs, then by our founder, who found two statements that said more than they prove; both are fixed. A reading by someone outside is open.

All of it is public, with steps to check it yourself: this repository, in `cosmos/`.

## What it doesn’t say

- That the physics is right. The values, the horizon’s entropy formula and Friedmann’s equation are hypotheses, measured or derived elsewhere.
- That the horizon is permanent. That depends on dark energy staying constant.
- That no process can store more than the count. That needs the holographic bound, a conjecture.
- That the Planck density is a limit, or that the world’s evolution is reversible.
- Anything about the readings. Lean checks mathematics. The verses are read, not proved.

What the sentence we publish may say: given the measured values, Lean checks the count, the ratio and the bound. It doesn’t check the physics that supplies the values, and it doesn’t check the reading.

## Credits

The reading, the questions and the plan for this work are our founder’s. The physics is older than IRL: Alexander Friedmann (1922), Albert Einstein (1917), Arthur Eddington (1930), Jacob Bekenstein (1973), Gary Gibbons and Stephen Hawking (1977), Gerard ’t Hooft (1993), Leonard Susskind (1995) and Raphael Bousso (1999). The measurements are the Planck Collaboration’s (2018), the SH0ES team’s (2022), the DESI Collaboration’s (2025), Chas Egan and Charles Lineweaver’s (2010), and CODATA 2022’s from NIST. The proofs stand on Mathlib. The proofs and this post were written with AI coding assistance; the checkers check the proofs, and what the statements mean is what the audit is for. None of the people or projects named here has reviewed or endorsed this work.

If you find a mistake in the physics, the mathematics or the reading, write to [hello@irl.ing](mailto:hello@irl.ing).
