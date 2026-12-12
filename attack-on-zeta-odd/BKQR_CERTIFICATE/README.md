# BKQR certificates at orders five and seven

Prepared 12 December 2026. **Uncompiled Lean source candidate.** A compiler result requires separate evidence for this exact source and target. The infinite growth hypotheses are open. Neither irrationality statement is claimed unconditionally.

## Entry points

Open [main.lean](BKQR_CERTIFICATE/main.lean). This is a standalone package using Lean 4.33.0 and the same Mathlib revision as the earlier BKQRH source. Its namespace is `BKQ.Certificate`. The two packages can coexist. This one does not import the full critical-strip proof. It uses neither RH nor a conclusion about any other odd zeta value.

The most economical candidate at order seven is

```lean
theorem zeta_seven_compact (eta : EtaEnclosure .seven) (hp : PrimeTen)
    (scalar : ScalarReplay .seven) (cx : Dyadic (h .seven)) :
    Irrational (riemannZeta 7).re
```

The same ten primes serve `zeta_five_compact`. Each order has its own scalar, integer sequence and growth condition. The user-facing indices start at the actual level j. The number seven in Growth is the chosen bound for both orders.

| Route | Formal inputs still to supply, by order | Mathematical status |
|---|---|---|
| `zeta_seven_compact`, `zeta_five_compact` | `EtaEnclosure`, `PrimeTen`, `ScalarReplay`, `Dyadic` | The first three have paper or finite evidence. Dyadic is open. |
| `zeta_seven_of_ten`, `zeta_five_of_ten` | `EtaEnclosure`, `TenCheck`, `Dyadic` | TenCheck groups the finite obligations. |
| `zeta_seven_of_dyadic`, `zeta_five_of_dyadic` | `EtaEnclosure`, `Replay16`, `Dyadic` | Full row alternative. |
| `zeta_seven_of_growth`, `zeta_five_of_growth` | `EtaEnclosure`, `Replay16`, `Growth` | Stronger step condition. A bound on the row also suffices via `seed_of_bound`. |

There are no project axioms or placeholder proofs in the supplied text. Each input is an explicit theorem argument. All Lean proof bodies still need elaboration and kernel checking on a matching native E: Leaner worker. Static review cannot resolve tactic failures or timeouts. The source does not constitute a formal certificate or a database entry.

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

The package is source only. The compatible Mathlib revision and toolchain are pinned in the manifest and toolchain files. The native build target is `+BKQR_CERTIFICATE:leanArts`. The nine dependency revisions match the Lean 4.33.0 foundation of PriorityBase/CanonicalIdentities at source revision `81ee01c3d945231e6afd193cea6bfef375bd74c5`. Any later build result is external to this source snapshot.

## Independent check of the finite inputs

The original root remains unchanged. The additional [Finite module](BKQR_CERTIFICATE/Finite.lean)
has a separate native target `+BKQR_CERTIFICATE.Finite:leanArts`.
Its [Lucas proofs](BKQR_CERTIFICATE/Spine/Lucas.lean) use one generator per prime,
factor each p − 1 completely, and apply Mathlib's Lucas primality test.
There are 73 modular exponent comparisons. The stand-alone module target
`+BKQR_CERTIFICATE.Spine.Lucas:leanArts` has no dependency on the zeta code.

[PrimeTen](BKQR_CERTIFICATE/Spine/PrimeTen.lean) connects the ten conclusions
to the selected indices. [Scalar](BKQR_CERTIFICATE/Spine/Scalar.lean) reduces
the real-number scalar input to an integer sum equality at the selected depth.
These files are candidates pending matching compiler results. The two
`zeta_*_of_integer_sum` statements explicitly require the integer equality,
the analytic enclosure, and the respective infinite dyadic hypothesis.
