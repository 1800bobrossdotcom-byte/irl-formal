module

/-
The field exists: x^128 + x^7 + x^2 + x + 1 is irreducible over GF(2) (docs/formal.md section 19; claims ledger C17).

Every bound in sections 15 to 18 counts roots of a polynomial over GF(2^128), and GF(2^128) is a field only because
GCM's polynomial (NIST SP 800-38D; src/tetelestai/field.js and formal/spark/src/tetelestai_mac.ads reduce by it) is
irreducible. That is a known result; until now the ledger carried it at paper level. Here it is kernel-checked by
Rabin's criterion (Rabin 1980, "Probabilistic algorithms in finite fields", Theorem 8): a polynomial f of degree n
over GF(q) is irreducible if and only if x^(q^n) ≡ x (mod f) and gcd(f, x^(q^(n/r)) − x) = 1 for every prime r
dividing n. For n = 128 = 2^7 the only prime is 2, so two checks: x^(2^128) ≡ x and gcd(f, x^(2^64) + x) = 1
(in characteristic 2, minus is plus).

Polynomials over GF(2) are bit sets in a Nat (bit i the coefficient of x^i), so the arithmetic is shifts and xors,
which Lean's kernel computes on big numbers natively (as do the external checkers with their Nat extensions);
`decide +kernel` then makes the kernel run the test. The theorem is the computation; Rabin's criterion itself is
cited, not proved here. The irreducibility itself is proved in Irl/BenOr.lean by another test (Ben-Or's: 64 gcds,
and Fermat's little theorem in GF(2)[x]/g from Irl/Fermat.lean), so ledger C17 is `lean`. Beside it, two polynomials
that are not irreducible fail the same test, kernel-checked too: the test is shown to say no.

The idea of carrying a known result at the same standard as a new one is Alexander S. Donahue's archive's
"Class E: known results formalized", read from his result sheet (November 2026).
-/

namespace Irl

@[expose] public section

/-- GCM's polynomial x^128 + x^7 + x^2 + x + 1, as bits: bit 128 and 135 = 2^7 + 2^2 + 2 + 1. -/
def gcmPoly : Nat := (1 <<< 128) ||| 135

/-- Multiplication by x modulo a degree-128 polynomial f (bit 128 set), for a of degree below 128: shift, and if
x^128 appeared, replace it by f's lower part. -/
def xtimes (f a : Nat) : Nat :=
  let b := a <<< 1
  if b >>> 128 = 1 then b ^^^ f else b

/-- a · b modulo f, shift-and-xor over the low n bits of b. -/
def mulmodGo (f : Nat) : Nat → Nat → Nat → Nat → Nat
  | a, b, 0, acc => acc
  | a, b, n + 1, acc => mulmodGo f (xtimes f a) (b >>> 1) n (if b &&& 1 = 1 then acc ^^^ a else acc)

def mulmod (f a b : Nat) : Nat := mulmodGo f a b 128 0

/-- a^(2^k) modulo f: k squarings. -/
def frob (f : Nat) : Nat → Nat → Nat
  | a, 0 => a
  | a, k + 1 => frob f (mulmod f a a) k

/-- a mod b in GF(2)[x]: cancel the leading term while a's degree is at least b's (fuel: a's degree + 1 steps). -/
def pmodGo (b : Nat) : Nat → Nat → Nat
  | a, 0 => a
  | a, fuel + 1 =>
    if a = 0 ∨ Nat.log2 a < Nat.log2 b then a
    else pmodGo b (a ^^^ (b <<< (Nat.log2 a - Nat.log2 b))) fuel

def pmod (a b : Nat) : Nat := pmodGo b a (Nat.log2 a + 1)

/-- Euclid's algorithm in GF(2)[x]. -/
def pgcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b => if b = 0 then a else pgcd fuel b (pmod a b)

/-- a^e modulo f by e multiplications, as field.js's pow does it. -/
def powmod (f a : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => mulmod f (powmod f a e) a

/-- mac.js's loop on real field elements: h = (h + b)·k per block, then the pad r. The tag of blocks bs under (k, r). -/
def macTagMod (f k r : Nat) : Nat → List Nat → Nat
  | h, [] => h ^^^ r
  | h, b :: rest => macTagMod f k r (mulmod f (h ^^^ b) k) rest

/-- shares.js's amdTag on real field elements: x^(d+2) + s_1·x + … + s_d·x^d, s given lowest first. -/
def amdTagMod (f : Nat) (s : List Nat) (x : Nat) : Nat :=
  (s.zipIdx.map (fun ⟨si, i⟩ => mulmod f si (powmod f x (i + 1)))).foldl (fun acc t => acc ^^^ t) (powmod f x (s.length + 2))

/-- Rabin's criterion for a degree-128 polynomial: x^(2^128) ≡ x (mod f), and gcd(f, x^(2^64) + x) = 1. -/
def rabin128 (f : Nat) : Bool :=
  frob f 2 128 == 2 && pgcd 300 f (frob f 2 64 ^^^ 2) == 1

/-- Spot checks of the arithmetic: x · x^127 = x^128 ≡ x^7 + x^2 + x + 1; (x + 1)^2 = x^2 + 1 in characteristic 2;
x^7 mod (x^3 + x + 1) = 1 (x^7 = 1 in GF(8)). -/
example : mulmod gcmPoly 2 (1 <<< 127) = 135 := by decide +kernel
example : mulmod gcmPoly 3 3 = 5 := by decide +kernel
example : pmod 128 11 = 1 := by decide +kernel

/-- **The field exists.** GCM's polynomial passes Rabin's test, so by Rabin's criterion it is irreducible over GF(2)
and GF(2)[x]/(gcmPoly) is the field GF(2^128) that field.js, the MAC, the shares and sections 15 to 18 rest on. -/
theorem gcm_poly_irreducible_test : rabin128 gcmPoly = true := by decide +kernel

/-- The test says no where it should: x^128 + x^7 + x^2 + x (divisible by x) and x^128 + 1 (= (x + 1)^128). -/
example : rabin128 ((1 <<< 128) ||| 134) = false := by decide +kernel
example : rabin128 ((1 <<< 128) ||| 1) = false := by decide +kernel

end
end Irl
