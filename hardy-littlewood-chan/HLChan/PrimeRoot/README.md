# Prime-root reduction of WX01

PrimeRoot PreLean r5 covers §§60–69 of CX_CHAN_MS_B-TIER.txt.
The [r4 build](https://github.com/randogelist/test/actions/runs/52044069285/job/160919469027)
compiled ChainLoss, Polarization and CountBlocks. It failed in FixedLimit.
The lower bound in `fixedRatioAll_of_fixedRatio` now uses `Tendsto.congr'`
to identify the quotient of functions with its pointwise formula.
The statements and hypotheses are unchanged. Native verification of this
revision is pending. `ROOT_MIXED` and `SPARSE_ROOT` remain open.

## What r3 adds

The archive retains all 15 r2 Spine modules and adds 22 more. The
ordinary endpoint sums squared errors over admissible k-subsets of
[1,B], with 1 ≤ B ≤ 4X and X=t². For each set D, the reference is
the singular series times the sum over 1 ≤ n ≤ X of the product
of 1/log(n+d) for d in D. These are positive shifts.

| Declaration | Inputs in addition to the stated criterion |
|---|---|
| `SPARSE_ROOT_IFF_ROSTER` | None |
| `SPARSE_ROOT_OF_PLAIN` | ReferenceBounds |
| `SPARSE_ROOT_IFF_PLAIN` | ReferenceBounds and AggregateLimit |
| `FIXED_RATIOS_OF_SPARSE_ROOT` | ReferenceBounds and AggregateLimit |
| `SPARSE_ROOT_IFF_WX01_OF_TRANSFER` | Both inputs and the transfer in §69.2 |
| `HARDY_LITTLEWOOD_OF_SPARSE_ROOT_OF_TRANSFER` | Both inputs and the transfer in §69.2 |

The fixed-pattern ratio uses all integer lengths. Its conclusion is
N_D(x)/F_D(x) → 1 for every fixed admissible positive shift set of
cardinality at least two. The last two declarations use the additional
weighted transfer. Only the implication to Hardy–Littlewood and the
direct ratio theorem take the sparse bound itself as a premise here.

### Inputs still to formalize

1. `ReferenceBounds` in Reference.lean is the quantitative estimate
   (273) for the Euler approximation, logarithmic losses and reference
   denominators. It has no prime tuple count premise.
2. `AggregateLimit` in WeightedMean.lean is (274), the limit of a
   ratio of totals and a bound on the second moment of the reference.
   The proof on paper uses the ordinary PNT and singular-series averages.
3. `PlainAt k ↔ ChanAt k` is the §69.2 passage between ordinary counts
   on squares and the native weighted Chan bound. This includes
   obstructed rows, shift conventions, prime powers, partial summation,
   and length and width uniformity.

All three are explicit hypotheses in the designated declarations.
The separate arithmetic task is to prove (260) for every fixed order
and exponent with a threshold uniform in the indicated widths.

### Source map for the new modules

| Modules | Role |
|---|---|
| Power, Rank, Dispersion | Integer powers, cyclic padding, actual roster variance |
| ChainLoss, Quadrature, CountBlocks, LocalScore | Lost starts, sampled reference, exact blocks, translation |
| TranslateRoster, FamilySize, Glue, ScoreTransfer | Copy injection, coverage, cardinality, common center |
| Average, WeightedMean | Alternative mean and the ratio of totals used in the main proof |
| NormalizedBlocks, Rate, Recover | The four-child mean, telescoping and quantitative calibration |
| IdealExtend, Widen | Enlarge widths using 49X − 3·16X = X |
| Plain, Reference, FixedLimit, Assemble | Ordinary discrepancies, local bounds, interpolation and implications |

## Integration

This archive adds a single directory to the project. Its paths start at
the root of [attack-on-stokes at Composite194 r4](https://github.com/randogelist/attack-on-stokes/tree/124c4747cd8c83ff7087c67253fce0856d18b8c0/hardy-littlewood-chan).
The base must already contain `HLChan.Composite194.main` and its imports.
No existing file, package definition, toolchain or scheduler configuration
is replaced. The intended native target is `+HLChan.PrimeRoot.main:leanArts`
in `hardy-littlewood-chan`. All new declarations live in
`MasterPackage.HardyLittlewood.PrimeRoot`.

## What to verify

1. `Step` proves the order argument, the exact least-factor test and
   the exclusion of predecessors at most 2t. An affine progression
   condition alone would count unselected factors.
2. `Deletion` and `Center` keep the finite Euler center intact and bound
   the error of deleting starts that touch at most 2t marked values.
3. `Rows` partitions surviving starts between all roots and tuples
   containing at least one selected large successor. It counts each
   start once. The result is `clean_identity`.
4. `Transfer` applies the r4 representative and rational-energy lemmas.
   `Mask` checks the same finite energy using just the excluded set.
5. `Polarization` gives the signed lower bound. `Minors` gives an exact
   sum of nonnegative terms, including the zero-energy case. The twin
   specialization gives a coefficient of four and zero minor mass.
6. `Count` uses the ordinary convention n+h. Its normalized count
   comparison takes the upper sieve bound `LossEstimate` from (230)
   as a hypothesis. This is the only branch requiring that bound.
7. `main` assembles the implications and includes the declarations for
   future axiom reports.

## Sparse integer criterion in r2

The six added modules use positive shifts n+d when defining the new count.
The original modules retain their original shift conventions.

| Module | What is prepared |
|---|---|
| KinGap | The gap quotient and the bound on related entries within one tuple |
| Factorial | The finite comparison q^a t! ≤ t^t and its reciprocal-log error |
| Directed | The one-sided inequality for weighted paths with coverage and traffic bounds |
| Doubling | A concrete directed graph, its exact traffic, variance bounds and the four-score identity |
| Calibration | The four-block comparison and dyadic telescoping given a qualitative limit and a step bound |
| Sparse | The integer test (260), score definitions, noncollision and variance comparisons |

`orderedRow` uses increasing binary codes. The list is padded cyclically
to the next power of two M. Each rank r is compared to 2r and 2r+1
modulo M. Only the positive increase contributes. The general graph
estimate in `Doubling` works for every periodic list, including M=1.

The paper argument for (261) is in §§64–66. The r3 source supplies a
conditional version through the inputs above. The axiom report commands
in main.lean await native execution.

## One remaining estimate

Write C for the retained successor contribution and D for the signed
deficit of the all-root sum relative to the original center. The weights
are k! times the actual cell multiplicities. Set A = ⟨C,C⟩, G = ⟨D,D⟩
and K = ⟨C,D⟩. The required bound is

    A + G − 2K ≤ c(k,ε) X^(1+ε) B^k.

Here X=t², k≥2, ε>0, and every sufficiently large t must work
simultaneously for all dyadic 1≤B≤X. The equivalent test in (239)
uses a reduced rational numerator and denominator. The identity
`pairRatio_eq` gives exactly the same rational number in (244).

`ROOT_MIXED_IFF_WX01`, `ROOT_MINORS_IFF_WX01` and
`HARDY_LITTLEWOOD_OF_ROOT_MIXED` use the r4 results without a
prime-root density hypothesis. They do not prove the missing estimate.
The ordinary comparison `ORDINARY_IFF_PRIME_ROOTS` is separate.
The paper proof of the sieve estimate is outside the source package.
