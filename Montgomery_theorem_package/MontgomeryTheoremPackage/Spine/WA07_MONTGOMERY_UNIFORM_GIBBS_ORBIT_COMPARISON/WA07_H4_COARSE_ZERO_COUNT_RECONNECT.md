# WA07-H4 coarse zero-count reconnect

Status: B-Tier E1 RECONNECT.
Research status: NOT an open Montgomery input.
Purpose: discharge CriticalHighShellPacketCountLaw from an existing unconditional
xi/theta/Jensen theorem package.

## 1. Existing unconditional provider

Repository source:

  LeanCutout/Hilber-Vector-Resolvent-Theory/
    29249c8ff158e97b20475320323206a29626e3b5/
    RiemannHypothesis/Xi/EntireXiMellinGrowth.lean

The source constructs

  entireXiPullbackThetaDyadicBoundaryGrowthData :
    EntireXiPullbackDyadicBoundaryGrowthData

from the actual theta-kernel Mellin representation.

The Jensen bridge then supplies

  entireXiPullbackThetaDyadicBoundaryGrowthData
    .toDyadicCumulativeCountData

with exact cumulative multiplicity count

  N_xi(2^n)
    <= C (n+1) 2^n + C0.

This is unconditional.  It does not assume RH or a Riemann--von Mangoldt
remainder theorem.

## 2. Exact zeta occurrence transport already proved

Repository source:

  RiemannHypothesis/Reduction/BacklundCanonicalDivisor.lean

contains an exact multiplicity-preserving equivalence between positive-height
xi-pullback occurrences and actual Mathlib nontrivial zeta-zero occurrences:

  canonicalPositiveHeightOccurrenceEquivZetaOccurrence

and the count identity

  canonicalPositiveHeightOccurrenceCount_eq_zetaWeightedZeroCount.

Thus no new zero table, multiplicity assumption, or analytic-order
identification is needed.

## 3. WA07 packet is only a subset

The standalone WA07 packet uses

  riemannZeta(s)=0,
  Re(s)=1/2,
  0<Im(s)<=T,

with analytic multiplicity.

This is a subtype of the positive nontrivial zeta occurrence set. Hence

  card(WA07 critical-line occurrences <= T)
    <= zetaWeightedZeroCountUpToHeight(T).

Therefore the unconditional xi dyadic count gives the coarse WA07 packet count

  card <= C' (1+T)(1+log(2+T))

after elementary interpolation between adjacent dyadic radii.

For T=2h this is exactly CriticalHighShellPacketCountLaw.

## 4. Consequence for square mass

BandlimitedWavelet_uncompiled.lean now proves the explicit coefficient bound

  |a_gamma| <= 20/(1+h).

ZeroCountSquareMass_uncompiled.lean proves

  CriticalHighShellPacketCountLaw
  + explicit coefficient bound
  -> CriticalHighShellSquareMassLaw.

Consequently, after the reconnect:

  unconditional xi/theta Jensen count
    -> CriticalHighShellPacketCountLaw
    -> CriticalHighShellSquareMassLaw.

The square-mass layer is therefore theoremic/classical infrastructure, not an
open WA07-H4 research leaf.

## 5. Formal work required

R1. Port or import the exact xi dyadic cumulative count provider into a package
    visible from Montgomery_theorem_package.

R2. Port the existing multiplicity-preserving xi/zeta occurrence equivalence,
    or prove the narrower injection needed here.

R3. Prove the dyadic-to-arbitrary-height interpolation for the WA07 occurrence
    count.

R4. Instantiate packetCount_to_squareMass.

No new analytical conjecture is required in R1--R4.

## 6. Dependency boundary

The standalone Montgomery package currently depends only on NativeMathlib433,
so importing the full RiemannHypothesis project directly would change its Lake
dependency surface.

Preferred implementation:
  port the narrow occurrence-count theorem and exact adapter into a small local
  reconnect module, preserving the existing standalone package boundary.

Alternative:
  add the RH package as an explicit path dependency only if the project decides
  that the larger dependency closure is acceptable.

## 7. Evidence boundary

The donor source is existing repository proof source, but this Montgomery
reconnect has not yet been compiled.  No current WA07 native pass or evidence
promotion is claimed by this document.
