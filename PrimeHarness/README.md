# PrimeHarness

PreLean source · 22 December 2026 · uncompiled

The project separates a Boolean test, its mathematical interpretation and the choice of prime inputs. The core accepts any proposition. Its residue application works for arbitrary finite families of real values. The polynomial application works for every real number.

## Main endpoint

```lean
import PrimeHarness.main
open PrimeHarness

example {Goal : Prop} (H : Harness) (A : Characterizes H Goal) :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue H.check p d) ↔ Goal :=
  harness_iff H A
```

A positive exponent is a finite witness. One prime must work at every level, and the witness exponent may depend on the level. An individual witness proves only the corresponding level.

## What an application supplies

| Interface | Inputs | Derived results |
|---|---|---|
| `Test` | Boolean function of level and modulus | Bounded search, witness verification and prime-only input |
| `Harness` | Test, a validity predicate, soundness and eventual acceptance of each valid level | Equivalence of one fixed base, a common prime and a separate prime per level with validity at every level |
| `Characterizes H Goal` | The goal makes all levels valid. Its negation makes all sufficiently high levels invalid | Equivalence to the goal for the preceding tests, cofinal successes and the positive prime schedule |
| `Rounding v` | Finite codes with decidable equality and integer approximations to M times each value, within 3/4 | A harness whose validity predicate is absence of integer differences between distinct codes |
| `Enclosure v` | Positive integer scale D and integer numerator n with absolute error below D/4 relative to D times M times the value | A rounding provider using only signed Euclidean division |
| `massValue x`, `polyValue x` | An arbitrary real x and one of the above approximation providers | A characterization of `Transcendental ℤ x` |

For a new goal that only needs the fixed-prime form, it also suffices to prove `H.AllValid ↔ Goal` and compose with `H.one_prime_iff`. Persistent failure is used for the cofinal variants.

## Computational surface

- `gapCheck M u` compares every pair of distinct indices. The remainder of their difference must lie in the closed interval [2, M−2]. It rejects moduli below 2. Duplicate residues on distinct indices fail.
- `search C p d fuel` returns the least successful exponent from 1 through fuel, or `none`. Exhaustion is inconclusive. The underlying search works for any natural base, with the growth theorem requiring a base of at least two.
- `verify C p d k` checks primality, positivity of the exponent and acceptance at the indicated power. No earlier exponents need to be supplied.
- `primeInput C p` rejects nonprimes and uses level ν₂(p−1) for odd primes. The prime 2 selects level 1. Its criterion requires successes at unbounded levels.
- `functional C depth p` takes any level schedule. The zero-based schedule `dyadicDepth` has the separate theorem `dyadic_rich` based on Dirichlet's theorem in arithmetic progressions.

## Polynomial application

The simplex at level d consists of nonnegative coefficient vectors on powers 1 through d of total mass at most d. For the alternative signed box every digit lies between −d and d. Level zero is a singleton. Integer offsets handle the constant term. If a nonzero polynomial P annihilates x, multiplying P by X gives an eventual collision. The simplex encodes its positive and negative parts separately. A transcendental x admits no such collision, since a difference of two distinct codes minus an integer is a nonzero polynomial.

For any pair, a successful test leaves strictly more than 1/(2M) between the exact code difference and every integer. Conversely, a separated finite family has a positive uniform distance from such collisions. All sufficiently large moduli therefore pass. This argument is proved in the residue modules, so the approximation provider has no additional prime-distribution obligation.

```lean
example (x : ℝ) (E : Enclosure (massValue x)) :
    (∀ d : ℕ, ∃ k : ℕ, verify E.rounding.test 2 d k = true) ↔
      Transcendental ℤ x :=
  enclosure_iff x E
```

The exact real-floor model `nearest` is noncomputable. To run a particular real input, instantiate `Rounding` or `Enclosure` with computable integer data. The pairwise implementation prioritizes a transparent correctness argument. It can be slow, particularly when finite subtypes enumerate and filter their ambient box.

## Project map and evidence

The root imports `PrimeHarness.main`. Its eleven Spine modules contain the definitions and proof drafts. `PrimeHarness.Examples` has twelve finite regression examples and two interface examples. It imports the main module and is isolated from the main proofs.

The package reuses Lean 4.33.0 and the existing Mathlib revision db584cd6d46c92f209a44c0f1c829460d327499d with its dependency manifest. The entry points for a future worker are `+PrimeHarness.main:leanArts` and `+PrimeHarness.Examples:leanArts`. The separate single-file edition is an alternative to the modular source tree, with the same main declarations. Import only one edition in any given project.

Status is source preparation and static inspection only. No Lean compilation, worker submission, or verification of any particular target is claimed.

## PreFix review

The original 55 public theorem statements, four structure declarations, namespace layout, import graph and toolchain pins are preserved. The static comparison also retained the five private theorem signatures and fourteen examples.

- The dyadic schedule now uses an explicit valuation at 2 and a single cancellation step. This avoids a trailing tactic after a rewrite that can close the goal.
- The circular gap, rounding and enclosure proofs expand products before linear arithmetic. The real cast of the threshold bound is explicit.
- The polynomial proofs use coefficient lemmas at the specified indices and examine the constant term directly. The simplex constructor proves each part of its membership condition explicitly.
- The bridge applications name the target proposition. The final reference theorem uses the qualified project name to distinguish it from the Mathlib theorem of the same short name.

The twelve closed examples agree with a separate arithmetic calculation. The two other examples depend on abstract inputs. None of the Lean examples or proofs has been run. A worker check of both the main and Examples modules remains outstanding.
