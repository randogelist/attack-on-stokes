# CX_LIOUVILLE to SCB · PreLean r3

Branch main · 28 December 2026  
Native source baseline in randogelist/attack-on-stokes at `5a8c26abdaf1633c5a3c601483e31c060eda8496`  
Module `Ramanujanse.T3Liouville.Converse.WorkCheck`  
Namespace `T3Liouville.Converse`

**PreLean r3.** Source candidate pending native verification. The
[r2 build on Leaner 7](https://github.com/randogelist/test/actions/runs/52362427720/job/161957655037)
reported two type mismatches. In `prefix_right`, the maximum belongs to the
nonnegative ray by an explicit membership proof. In `record_core`, a pointwise
identity identifies normalized production with the continuous quotient.
Two redundant tactic sequences in `Tests` have also been simplified.
The theorem statements and hypotheses are unchanged.
The existing R08–R09 equivalence is an imported result. WX01 remains open.
The target is the implication at the same fixed positive viscosity, with the original
quantifiers on the datum, drift parameters and cutoff sequence.

```lean
def WX01 (ν : ℝ) : Prop := ¬ CX_LIOUVILLE ν → StoppedCommutatorBound ν
```

## Exact reductions in the candidate

| Scope | Declaration | Statement |
|---|---|---|
| ν > 0 | `WX01_IFF_CLOCK_TRANSFER` | WX01 ν ↔ (FixedDrop ν hν → LossDrop ν hν) |
| ν > 0 | `WX01_IFF_EQUIVALENCE` | WX01 ν ↔ (SCB ν ↔ ¬CX_LIOUVILLE ν) |
| ν = 1 | `UNIT_WX01_IFF_RECORD_OMISSION` | WX01 1 ↔ (FiniteFront 1 → Omission) |
| ν = 1 | `UNIT_WX01_IFF_BAND` | WX01 1 ↔ (FiniteFront 1 → BandedFront) |
| ν = 1 | `UNIT_FAILURE_IFF_DESCENTS` | Failure ↔ a finite front exists and every finite front has arbitrarily late complete descents through every positive band above every prescribed record height |

The conclusions on the right may have a new datum. No viscosity scaling or uniformity
across different viscosities is assumed. The physical reductions use the unit-viscosity
calibration in AN02Calibration. The two clock statements work for all ν > 0.

### Clock comparison

At physical cutoff N = n+1 the state x(t) is the original projected Galerkin solution.
For any energy ball containing the initial state, `normDrop_eq_payment` identifies
the evaluation norm at x(0) minus the evaluation norm at x(t) with the paid action
through t. Restart at x(t) and additivity give the identity. The theorem
`one_test_all_times` chooses a single original unit polynomial at the initial point
whose signed drop approximates the payment from below to within ε simultaneously
for every t ≥ 0. No maximizer is assumed.

FixedDrop requires these drops to tend to +∞ along all cutoffs at one positive
deadline. LossDrop measures them instead at the infimum of strict reciprocal drift
violations before 1/γ, with fixed positive r and γ. The infimum need not itself
violate the inequality. The guard holds exactly for thresholds at most the height
there. The energy identity and a cubic differential inequality compare this height
and the payment in both directions. The implication LossDrop → FixedDrop follows
by extending to 1/γ. The reverse implication remains the target.

### Records

Put g = 1 + e and F = e′/g² with e the physical half-enstrophy. A record is a
time t with g(s) ≤ g(t) for every 0 ≤ s ≤ t. A finite maximal front supplies
a bounded function J with J′ ≥ g on each compact prefix. Choose a cutoff whose
half-enstrophy is within 1 throughout that prefix. With coefficient energy E,
use J(s) = 2s + (E(0) − E(s))/4. The uniform bound is independent of the cutoff.

Maximizing log g − kJ produces late high records with F arbitrarily large.
The first later hit of a smaller positive value remains a record. Thus omitting
one positive value at every sufficiently high record is equivalent to an eventual
positive lower bound on F. No second-derivative estimate enters this proof.

An alternative test requires F′ ≥ −Cg at high records in one band 0 < a ≤ F ≤ b,
with a < b, and differentiability there. A full record descent from b to a costs
at least b−a in the increment of CJ. For any finite stack of descents one J can
be chosen on the whole stack. This rules out arbitrarily many descents.
This argument uses normalized F directly. The separate shape derivative Q in
equation (20) of the B-Tier note is outside the present package.

## Static polynomial tests and scope

The real polynomial, radius, phase, viscosity, strict inequalities, logarithmic
discount and continuous gate use the conventions of equations (1) and (19b)
in CX_LIOUVILLE_TO_SCB_B-TIER.txt. A ν p is StaticTest ν 0 p and B ν c is
StaticTest ν c 1. In particular A ν 1 and B ν 0 are definitionally identical.

* `certificate_prefix_lt` bounds the discounted integral of g^c g^p χ on
  every finite prefix by g(0)^c when the polynomial starts below one.
* `STATIC_TEST_NOT_CX` excludes CX from any StaticTest with c,p ≥ 0.
  It adds a multiple of the kinetic energy to g^c P to cover high production.
  The vanishing discount contradicts the uniform enstrophy bound under NSE_B.
* `positiveTail_iff_bounded_cost` is the weighted integral criterion for a
  RecordProfile. It requires the differentiability and forward high-record
  smoothing hypotheses stated there. Only RecordCore is supplied natively.
* `WX01_IFF_LIFT_OF_ATTACHMENTS` and `WX01_IFF_WEIGHT_OF_ATTACHMENTS`
  display three explicit directions each. They require construction of the
  low test from FixedDrop, extraction of LossDrop from the high test, and
  construction of that high test from LossDrop. These are formalization
  obligations for this route. The clock and record reductions use none of them.

This package covers the indicated reductions and parts of BX01–BX07. Other
material still outside this source includes the dyadic measure version, the
polynomial approximation direction of the discounted resolvent, the full
varying-cutoff diagonal argument, and the examples in BX08–BX09.

## Files

* `Spine/Bound.lean`, `Loss.lean`, `Gap.lean`, `Clocks.lean` contain the native clock route.
* `Spine/Occupation.lean`, `Band.lean`, `Front.lean` contain the scalar and physical record route.
* `Spine/Discount.lean`, `Resolvent.lean`, `Discounted.lean` give the scalar comparison.
* `Spine/Tests.lean`, `Chain.lean`, `Prefix.lean`, `Barrier.lean` give the polynomial route.
* `main.lean` collects the results. `WorkCheck.lean` specifies interface checks and examples.

The ZIP uses repository-relative paths. The separate native file combines the same
sources and retains the required project imports. The standalone file uses Mathlib
alone and contains the scalar results and algebra. These editions share declarations
and are intended for separate use.
