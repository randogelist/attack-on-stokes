# BKQR certificates at orders five and seven

## Active route through BKQRH

**[CertifiedInputs](BKQR_CERTIFICATE/CertifiedInputs.lean) passed the native work check.**
[Leaner 02](https://github.com/randogelist/test/actions/runs/48983863270/job/150662768552)
finished with exit 0 at [ba43a6e8fd](https://github.com/randogelist/attack-on-stokes/commit/ba43a6e8fd699e45ab9f7592ed785657ce50a59b).
The build includes the prime restriction, progression density, polynomial
reduction, and both formulations of the two-order certificate.

The checked statement `bkqrh_57_of_enclosures` still takes
`PrimePolynomialWeyl` and `ZetaEnclosures` as proof inputs. The resulting
`BKQRH_57` uses the project's original BKQRH conjecture. The alternative
`bkqrh_57_of_estimates` replaces the enclosure input with the Euler–Maclaurin
remainder and the accuracy of the 26 Taylor centers. Proving the implication
from BKQRH alone still requires these auxiliary proofs. Lake reported local
changes in all nine cached dependencies. Final certification remains open.

[The joint certificate](BKQR_CERTIFICATE/main.lean) uses the critical-strip
conjecture for the prime-pair continuation. The [short proof](BKQRH.md)
identifies a bound of 1/128 on the total weight of rational rows.
The root exposes three auxiliary inputs. [Apery.lean](BKQR_CERTIFICATE/Apery.lean)
supplies the order-three proof from Beukers' integrals and the prime number
theorem. The remaining proof inputs in that specialization are the prime-limit
evaluation and the disk bounds. The [rational checker](BKQR_CERTIFICATE/Adaptive.lean)
can use the same cutoff for both orders. The earlier finite-grid results are
available separately below.

The [native work check on Leaner 08](https://github.com/randogelist/test/actions/runs/48981607760/job/150655599424)
for [39ce9c790f](https://github.com/randogelist/attack-on-stokes/commit/39ce9c790f271ce7dbe1b5c166e4a1fd8f709ecc)
finished with exit 0 for the Adaptive module, including the BKQRH implication
as an import. Lake reported local changes in the cached dependency checkouts.
This build covers the generic checker only. The three particular shared examples
are separate arithmetic checks.

The [package root on Leaner 08](https://github.com/randogelist/test/actions/runs/48981848263/job/150656375650)
finished with exit 0 at [be9c5062ab](https://github.com/randogelist/attack-on-stokes/commit/be9c5062aba7b1fd9c097d059fc1e1893b75e396).
This check includes the cofinal criterion and its converse under the evaluated
pair law. The local dependency-change warnings also apply here.

| Additional module | Exact revision | Native work result |
|---|---|---|
| [Apery](BKQR_CERTIFICATE/Apery.lean) | [6f1a25a13e](https://github.com/randogelist/attack-on-stokes/commit/6f1a25a13e462bee46b1962c3da59f91c8a3dd54) | [Leaner 02, exit 0](https://github.com/randogelist/test/actions/runs/48981988581/job/150656815385) |
| [Enclosures](BKQR_CERTIFICATE/Spine/Strip/Enclosures.lean) | [06d81ed4ac](https://github.com/randogelist/attack-on-stokes/commit/06d81ed4ace39507226c170120457391face62a5) | [Leaner 08, exit 0](https://github.com/randogelist/test/actions/runs/48982093634/job/150657170355) |

Each result covers the named module and its imports on that revision.
The project specializations draw on sibling source trees in the
same repository. The pins are Lean 4.33.0 and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. The builds reported local
changes in the cached dependency checkouts. Final certification is outstanding.

## Additional native targets

[CertifiedInputs](BKQR_CERTIFICATE/CertifiedInputs.lean) uses the project
predicate `BKQ.PrimeBKQRH` directly. The final declaration consumes the
prime polynomial theorem, an Euler–Maclaurin error bound and the accuracy
of the 26 Taylor centers. The [proof outline](BKQRH.md) explains why these
are distinct from the critical-line conjecture. The [adaptive examples](witness/adaptive.py)
and [disk comparisons](witness/disk_samples.py) concern separate finite calculations.

| Target | Source | Native job | Result |
|---|---|---|---|
| DiskSamples | [2dcc2d33b2](https://github.com/randogelist/attack-on-stokes/commit/2dcc2d33b2706510c36303cd96edbd105c7227a3) | [Leaner 08](https://github.com/randogelist/test/actions/runs/48982837328/job/150659549085) | Exit 0 |
| Native | [c0f07fbb10](https://github.com/randogelist/attack-on-stokes/commit/c0f07fbb107281a228fcae7b381926800c4846bf) | [Leaner 02](https://github.com/randogelist/test/actions/runs/48982507978/job/150658469231) | Exit 1 in Arithmetic |
| CertifiedInputs | [dbff74a000](https://github.com/randogelist/attack-on-stokes/commit/dbff74a00033514659e9a8eed5e0dc5ca6e5c0dc) | [Leaner 02](https://github.com/randogelist/test/actions/runs/48983017470/job/150660093057) | Exit 1 in Arithmetic |
| CertifiedInputs | [8a73390eca](https://github.com/randogelist/attack-on-stokes/commit/8a73390eca885d4b81c08a6c2fba5e5b3d158e9c) | [Leaner 02](https://github.com/randogelist/test/actions/runs/48983273544/job/150660914515) | Exit 1 in PrimeRestriction |
| CertifiedInputs | [ba43a6e8fd](https://github.com/randogelist/attack-on-stokes/commit/ba43a6e8fd699e45ab9f7592ed785657ce50a59b) | [Leaner 02](https://github.com/randogelist/test/actions/runs/48983863270/job/150662768552) | Exit 0 |

The failures in Arithmetic and PrimeRestriction came from Lean elaboration. The runner fetched
the requested sources and produced terminal build records for both.

The first correction gave the polynomial's prime argument the explicit type
`ℕ` and moved the coercion to `ℤ` into `polyValue`. At revision `8a73390eca`
Lean built Arithmetic and stopped at a quotient in `restriction_of_twists`.
The [next request](https://github.com/randogelist/test/blob/f1783b1bab21ddf752c1acf8bb3fe93c31234c48/requests/bkqr-divide57-ba43a6e8fd-e02-r3.json)
uses `Pi.div_apply` before cancelling the common denominator in both
[PrimeRestriction](https://github.com/randogelist/attack-on-stokes/blob/ba43a6e8fd699e45ab9f7592ed785657ce50a59b/BKQRH_OZI/BKQRH_ODD_ZETA_IRRATIONALITY/Spine/PrimeRestriction.lean)
and [Density](https://github.com/randogelist/attack-on-stokes/blob/ba43a6e8fd699e45ab9f7592ed785657ce50a59b/BKQRH_OZI/BKQRH_OZI/Spine/Density.lean).
The DiskSamples pass verifies the implication given the sample accuracy
and remainder estimates. Those estimates remain inputs.

These job links identify the exact requests. Only matching terminal results
can establish native work passes. Earlier Euler–Maclaurin attempts
[a30934927e](https://github.com/randogelist/test/actions/runs/48982370831/job/150658052169)
and [467ba12831](https://github.com/randogelist/test/actions/runs/48982608462/job/150658800512)
stopped at the shifted chain rule. The subsequent source specifies both
functions in the composition explicitly.

## Earlier fixed-cutoff work

**Native work checks for Lean 4.33.0** · 12 December 2026

The root, the ten Lucas proofs and the combined finite-input module compiled successfully.
The table records the exact source revisions. No unconditional irrationality claim or
final proof certification follows from these checks.

| Module | Source | Native worker | Evidence |
|---|---|---|---|
| `BKQR_CERTIFICATE` | [9733a9e487](https://github.com/randogelist/attack-on-stokes/commit/9733a9e487d49863d28bc9075bcd0da0053c98c2) | Leaner 08 | [FINISHED, build exit 0](https://github.com/randogelist/test/actions/runs/48979954824/job/150650307761) |
| `BKQR_CERTIFICATE.Spine.Lucas` | [9733a9e487](https://github.com/randogelist/attack-on-stokes/commit/9733a9e487d49863d28bc9075bcd0da0053c98c2) | Leaner 02 | [FINISHED, build exit 0](https://github.com/randogelist/test/actions/runs/48979986539/job/150650392701) |
| `BKQR_CERTIFICATE.Finite` | [9733a9e487](https://github.com/randogelist/attack-on-stokes/commit/9733a9e487d49863d28bc9075bcd0da0053c98c2) | Leaner 08 | [FINISHED, build exit 0](https://github.com/randogelist/test/actions/runs/48980160840/job/150650938326) |

Lake warned that the native dependency checkouts, including Mathlib, had local changes.
The controller checks each pinned Git revision and the dependency lock. These checks do
not establish a clean working tree. The results here are native work checks, with no
separate clean-environment certification. The compiler also reported tactic style warnings and a warning about the exponentiation threshold in Scalar.lean.

The [first root check](https://github.com/randogelist/test/actions/runs/48977581682/job/150642576548)
failed in `SmallSeed.lean`. The correction proves a lower bound for a symbolic level
before specializing to 16. The purely numerical inequality now takes the denominator and
error coefficient as parameters. This avoids evaluating a large prime window to establish
positivity. The two thresholds and the public theorem statements are unchanged.

## Fixed-cutoff entry points

The shortest list of fixed-cutoff premises is available in [Finite.lean](BKQR_CERTIFICATE/Finite.lean).
The ten primality proofs are supplied by `primeTen_verified` in this module's imports.
The two remaining finite scalar identities have been checked with integer arithmetic outside Lean.

```lean
theorem zeta_seven_of_integer_sum (eta : EtaEnclosure .seven)
    (hs : sumReplay .seven) (cx : Dyadic (h .seven)) :
    Irrational (riemannZeta 7).re
```

The analogous order-five declaration is `zeta_five_of_integer_sum`.
For each order, `sumReplay` is one exact integer equality at depth 474 or 663.
The analytic `EtaEnclosure` still needs its Lean proof. The conjectural condition
`Dyadic` must hold at every checkpoint for the chosen order.

The earlier fixed-cutoff statements remain in [main.lean](BKQR_CERTIFICATE/main.lean). They use neither RH nor a conclusion about any other odd zeta value.

The ten-prime interface in the original root is

```lean
theorem zeta_seven_compact (eta : EtaEnclosure .seven) (hp : PrimeTen)
    (scalar : ScalarReplay .seven) (cx : Dyadic (h .seven)) :
    Irrational (riemannZeta 7).re
```

The same ten primes serve `zeta_five_compact`. Each order has its own scalar, integer sequence and growth condition. The user-facing indices start at the actual level j. The number seven in Growth is the chosen bound for both orders.

| Route | Formal inputs still to supply, by order | Mathematical status |
|---|---|---|
| `zeta_seven_of_integer_sum`, `zeta_five_of_integer_sum` | `EtaEnclosure`, `sumReplay`, `Dyadic` | The primality premise has been discharged. Dyadic is open. |
| `zeta_seven_compact`, `zeta_five_compact` | `EtaEnclosure`, `PrimeTen`, `ScalarReplay`, `Dyadic` | The first three have paper or finite evidence. Dyadic is open. |
| `zeta_seven_of_ten`, `zeta_five_of_ten` | `EtaEnclosure`, `TenCheck`, `Dyadic` | TenCheck groups the finite obligations. |
| `zeta_seven_of_dyadic`, `zeta_five_of_dyadic` | `EtaEnclosure`, `Replay16`, `Dyadic` | Full row alternative. |
| `zeta_seven_of_growth`, `zeta_five_of_growth` | `EtaEnclosure`, `Replay16`, `Growth` | Stronger step condition. A bound on the row also suffices via `seed_of_bound`. |

There are no project axioms or placeholder proofs in the supplied text. Each input is an explicit theorem argument. Each build above checks only the named target and its imports. Additional inputs must still be discharged to obtain stronger conclusions.

## What is actually computed

The two exact level-16 upper fractions from the existing calculators are in [Seed.lean](BKQR_CERTIFICATE/Spine/Seed.lean). Rounding gives 32,770 for order five and 32,769 for order seven. `Replay16` asserts that the full finite row equals the corresponding integer pair. Checking the last division alone does not establish that equality.

The much smaller [ten-prime certificate](witness/ten-primes.json) has a standalone [Python checker](witness/check.py). The checker uses only Python standard-library integer arithmetic. It checks the complete factorization of each p−1 and the Lucas witnesses, reconstructs the scalars by summing binomial tails backwards, and checks all ten pair gaps across the two orders. The Python check passed. It is separate from Lean and has no access to the infinite growth claims. The depth values are 474 and 663. The exact numerators and denominators in [Compact.lean](BKQR_CERTIFICATE/Spine/Compact.lean) describe the two lower approximations, not the full prime averages.

## Why five pairs suffice for the dyadic seed

Use G = 2^56 and the level-16 grid. The ten primes are p = 1 + m·16! with m paired as follows. The gaps are integer distances on the circle of circumference G.

| Multipliers | Order five gap | Order seven gap |
|---|---:|---:|
| 4, 204 | 32472941680987093 | 32043496228678791 |
| 22, 65 | 33923230640592889 | 35571742727638216 |
| 24, 195 | 34994891208844896 | 34967600007327025 |
| 25, 311 | 35044899237223393 | 34750504492021769 |
| 31, 429 | 31623167923361800 | 33165239829738021 |

All five gaps at either order are at least 7G/16. Let A be the common integer scaling factor on weights, W their sum and S the ordered sum of weighted grid distances. Every sampled weight lies between 15A/16 and A because every p−1 is divisible by the relevant base. There are at most 2^18 candidates, so W ≤ 2^18 A.

Fix a sampled q. For each pair, the sum of the two distances to q is at least the distance between the pair. The ten primes are distinct. Keeping only their contributions in the column at q gives a lower bound 5·15·7·A·G/256. Multiplication by the weight at q and summation gives 256 S ≥ 525 A G W. With D = G W² this implies 2S/D ≥ 525/2^25. The two-sided allowance for the phase errors is at most 13/2^25, using only the lower bound p > 16! for the smallest sampled prime. The corrected average is therefore at most

    1 − (525 − 13)/2^25 = 1 − 1/65536.

Upward rounding gives h(16) ≤ 65535. This proves enough for the dyadic criterion on paper. This argument alone does not give the stricter h(16) < 36864 for the stepwise route, and does not compute the exact full-row value.

## Why rationality forces a full grid value

The integer row itself is sufficient. There is no need to identify finite samples with a limiting prime law or to prove the harmonic Euler–Maclaurin expansion inside this argument.

Suppose θ = a/b, b positive. For j ≥ max(32,b) the denominator divides j! and hence p−1 for each selected prime. P(p) is p^5(p−1) or p^8(p−1). Thus G P(p) θ is a multiple of G. The lower approximation u has 0 < G P(p)(θ−u) < 1 by the eta enclosure and the depth test, with G = 2^(40+j). Its floor is consequently one less than that multiple. The additional integer correction is zero because p > j! ≥ G. Every grid residue is −1 modulo G. The distance sum vanishes and the ceiling is 2^j. The same value is assigned to an empty row.

Writing U(j) = h(j)/2^j, the open Dyadic condition is 2U(2j) ≤ 1 + U(j) for j = 16·2^r, r ≥ 0. With U(16) < 1 it keeps all those values below one. This contradicts eventual saturation. The first unverified doubling is 16 to 32. The stepwise condition instead bounds U(j+1)−U(j) by 7/[j(j+1)] for all j ≥ 16. With the stricter seed it implies the dyadic condition.

## Why the scalar enclosure is a separate formal task

For s = 5 or 7, put c = 2^(s−1), T_i = Σ_{k=i}^L binom(L,k) and S = Σ_{i=1}^L (−1)^(i−1) floor(T_i / i^s). The interval is c(S ± (L+1))/((c−1)2^L). Integrate the L terms of the geometric expansion of 1/(1+x) in powers of (1−x)/2 on [0,1] against (−log x)^(s−1)/(s−1)!. The moment of x^(i−1) is 1/i^s. The signed polynomial coefficients are (−1)^(i−1) T_i/2^L by Pascal's identity, the integrated tail is strictly below 2^(−L), and the floors cost at most L/2^L. The full integral is the alternating Dirichlet series, equal to (c−1)ζ(s)/c. This proves the claimed bound on paper. The package leaves this argument for the actual real part of Riemann zeta as `EtaEnclosure`.

## Source map

* [Growth](BKQR_CERTIFICATE/Spine/Growth.lean) contains the sequence arguments and the reduction to dyadic checkpoints.
* [Rows](BKQR_CERTIFICATE/Spine/Rows.lean) defines both concrete sequences and the least precision search.
* [Saturation](BKQR_CERTIFICATE/Spine/Saturation.lean) gives the rational-case grid argument.
* [Seed](BKQR_CERTIFICATE/Spine/Seed.lean) handles the captured fractions, exact replay and a weaker bound.
* [Pairs](BKQR_CERTIFICATE/Spine/Pairs.lean) and [SmallSeed](BKQR_CERTIFICATE/Spine/SmallSeed.lean) give the ten-prime reduction.
* [Compact](BKQR_CERTIFICATE/Spine/Compact.lean) separates primality and scalar replay from the small integer gap calculations.

The package is source only. The compatible Mathlib revision and toolchain are pinned in the manifest and toolchain files. The native build target is `+BKQR_CERTIFICATE:leanArts`. The nine dependency revisions match the Lean 4.33.0 foundation of PriorityBase/CanonicalIdentities at source revision `81ee01c3d945231e6afd193cea6bfef375bd74c5`. The linked logs record the exact build source, runner and terminal exit.

## Independent check of the finite inputs

The additional [Finite module](BKQR_CERTIFICATE/Finite.lean)
has a separate native target `+BKQR_CERTIFICATE.Finite:leanArts`.
Its [Lucas proofs](BKQR_CERTIFICATE/Spine/Lucas.lean) use one generator per prime,
factor each p − 1 completely, and apply Mathlib's Lucas primality test.
There are 73 modular exponent comparisons. The stand-alone module target
`+BKQR_CERTIFICATE.Spine.Lucas:leanArts` has no dependency on the zeta code.

[PrimeTen](BKQR_CERTIFICATE/Spine/PrimeTen.lean) connects the ten conclusions
to the selected indices. [Scalar](BKQR_CERTIFICATE/Spine/Scalar.lean) reduces
the real-number scalar input to an integer sum equality at the selected depth.
The two
`zeta_*_of_integer_sum` statements explicitly require the integer equality,
the analytic enclosure, and the respective infinite dyadic hypothesis.
