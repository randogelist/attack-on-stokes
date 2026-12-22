# FRONTIER10C · E01–E10 PreFix 2

Branch main · Native work check · 22 December 2026

**Status** — source only. All ten original propositions have candidate proof bodies in `FRONTIER10C.Proof`. The entry theorem `FRONTIER10C.main : FRONTIER10C.Targets` has no added hypotheses. The sources await native Lean elaboration and kernel verification. The assigned worker is `leaner-e-02`. The requested target `+FRONTIER10C.main:leanArts` imports all 17 Spine modules. A build result must be tied to the exact source revision.

The ten propositions, definitions and quantifier order in [Statements.lean](FRONTIER10C/Spine/Statements.lean) are unchanged from the PreLean release. The earlier conditional wrappers remain available. The [mathematical note](FRONTIER10C.md) records the on-paper derivations and the [index](endpoints.json) identifies the candidate declarations.

## Second review

The second pass preserves the statement module and the public endpoint signatures. It makes the casts and powers in the tail bounds explicit, checks that the leading variable belongs to the polynomial, and makes the power series coefficient and Vandermonde arguments more explicit. The [static report](evidence/PreFix2.txt) records what was checked.

For an individual Euler derivative \(X_{w,j}=\Theta^j F_w\), the first nonzero coefficient is at \(L=2\) if the first bit is zero and \(L=6\) otherwise. Its value \(L^j\) is a unit at every prime greater than \(L\). The source now includes an exact one-bit test and characterizes every common accepting prime.

~~~lean
theorem runFirst_iff (w : Path) (j p : ℕ) :
    runFirst (w 0) p = true ↔ Gate (jet (w,j)) p

theorem gate_all_jets_iff (p : ℕ) :
    (∀ w : Path, ∀ j : ℕ, Gate (jet (w,j)) p) ↔ Nat.Prime p ∧ 7 ≤ p
~~~

The uniform test applies to a single unscaled generator of any order. For general polynomial combinations the full coefficient test remains necessary in this construction. For instance, \(7F_w\) fails at \(p=7\). The optional `same_prime_jet` keeps the same prime across all levels given an evaluation bound at the specified rational point.

[JetCheck.cjs](evidence/JetCheck.cjs) compares the one-bit test with exact sparse integer coefficients on 256 binary prefixes, 38 orders and inputs from 0 to 727 inclusive. It also checks the scaled counterexample. Its [finite report](evidence/JetCheck.txt) records 7,081,984 comparisons.

## Proof map

| ID | Source in `FRONTIER10C/Spine` | Principal step |
|---|---|---|
| E01 | Prefix | Binary order, bands and factorial separation |
| E02 | Tails | Weighted geometric majorant after removing the leading term |
| E03 | Tails | Comparison at the same depth for every positive real power |
| E04 | Decoding, Tails | Stirling bounds and rounding error below one half |
| E05 | Laurent | Absorb earlier factors into a power of the final differing tail |
| E06 | Laurent | Select the least exponent and divide normalized finite sums |
| E07 | Truncation, Place, LogBound | Bound the support, adjoin the finite set of points and bound the height of every prefix |
| E08 | Gap, Dominance, Descent | Weight the errors, select an active variable and descend in total degree |
| E09 | Finite, Sampling, Window | Collect coefficients, isolate factorial multiplicities and invert the Vandermonde blocks |
| E10 | Recognition, Finite, Test, Seven | Use E08 for soundness, E09 for the converse and a finite coefficient test |

## Public targets

The numbered candidate declarations are `FRONTIER10C.Proof.E01` through `FRONTIER10C.Proof.E10`. All statements below are in [main.lean](FRONTIER10C/main.lean).

~~~lean
theorem main : Targets

theorem single_prime (P : Poly) (t : Point) :
    (∃ p : ℕ, Gate (expand P) p) ↔ Transcendental ℚ (atPoint P t)

theorem accepted_prefix (P : Poly) (a : ℕ → ℚ) (p : ℕ)
    (ha : ∀ m : ℕ, 0 < m → m < p → a m = PowerSeries.coeff m (expand P))
    (hr : runTest a p = true) :
    ∀ t : Point, Transcendental ℚ (atPoint P t)
~~~

The agreement hypothesis covers exactly the indices `1 ≤ m < p`. The conclusion concerns the specified polynomial presentation. The checked prefix alone cannot establish that an arbitrary series has this presentation. The candidate `all_euler_values` applies the prime-7 witness to every order and every allowed point. `all_path_values` specializes it to order zero.

## Package and checks

The Lake package is in `FRONTIER10C/` at the repository root. This copy includes the nine pinned dependencies from the [PrimeHarness lock](https://github.com/randogelist/attack-on-stokes/blob/7838568addb5d117517542b0ce394806297b969c/PrimeHarness/lake-manifest.json), with the local package name updated and the Mathlib scope made explicit in `lakefile.toml`. The Lean files match PreFix 2. The reports in `evidence/` describe the static review before submission. Its default target imports `FRONTIER10C.main`. It uses Lean v4.33.0 and the Mathlib revision in `lakefile.toml`. The separate combined .lean file is an alternative copy of this import graph with a single Mathlib import. Keep it separate from the modular target to avoid duplicating declarations.

Two independent source drafts are outside the default import graph. [NormBound.lean](optional/NormBound.lean) derives the E07 lower bound by denominator clearing and conjugate products. [PrimeAdapter.lean](optional/PrimeAdapter.lean) needs the external PrimeHarness library. Its `same_prime_of_prefix` takes a rational evaluation bound and finite coefficient agreement, then retains the same accepting prime at every level. The exponent can depend on the level.

The arithmetic reports can be replayed in one step from this directory using Node.js.

~~~powershell
node .\evidence\Replay.cjs
~~~

The reports cover finite cases only. Static checks do not validate Lean syntax, typeclass resolution, proof terms or kernel acceptance. No native PASS is claimed.
