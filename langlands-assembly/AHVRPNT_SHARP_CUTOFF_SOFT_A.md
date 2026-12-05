# Literal AHVRPNT sharp-cutoff Soft-A closure

Status: PREPARED_NOT_NATIVE_VERIFIED
Branch: langlands-angle
Package: langlands-assembly
Native target: +LanglandsAssembly.AHVRPNTSharpCutoffMaster:leanArts

## Input provenance

The historical source is randogelist/AHVRPNT at
03d04eadf1a3f54943ee2020a54492f552deaab7, project/src/AHVRPNT.lean.
Its actual receiving theorem requires ArithmeticHilbertVectorResolvent.
The new literal primeStatistic, multiplicity, zeroStatistic, width and correction
definitions reproduce the historical formulas from AHVRPrimeArithmetic,
AHVRPrimeReconstruction, AHVRPrimeResponse and AHVRPrimeZeros. The completion
is copied from the retained AHVR-4330-v6 AHVRCharacter source; its principal
entireRiemannXi formula is copied from the retained HVR Xi/Definitions source.
No historical right-half-plane nonvanishing proof or target RH axiom is imported
as a proof of the new reduction. The premise-free AHVRPNT_UNCONDITIONAL
is the user's standing hypothesis, explicitly admitted as ahvrpntUnconditional.
It is not the verified type of the original AHVRPNT theorem.

## Chain

1. SharpReconstruction on actual Dirichlet prime-power cutoffs.
2. LocalL1Bound via the actual Mathlib Banach-Steinhaus theorem.
3. SubpolynomialCancellation via a proved prefix-record contraction.
4. FixedAbscissaCauchy via the fixed-abscissa tail rate and its proved decay.
5. HolomorphicResponseLimit on Re(s)>1/2.
6. Right zero exclusion via the analytic identity theorem and the strict drop
   in analytic vanishing order of the derivative.
7. PrimitiveDirichletGRH via the existing PLSI normalization/harness.
8. Registered Dirichlet GRH atlas, existing DirichletDedekindBridgePackage,
   and selected full Dedekind/Grand/Universal Cayley equivalence conditions.
9. Global and universal PLSI conservation, and finite unramified Ramanujan
   via the compiled HVR-Satake transport under HST and central-character
   unit product; hence local and global-local PLSI conservation.

The generic receiving theorem AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE takes
the literal AHVRPNT reconstruction as an explicit premise.
REGISTERED_AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE uses the admitted standing input
and the existing registered HVR/Dirichlet/Cayley project endpoints.
It does not require ARE or an independent Dedekind-RH inhabitant.
AHVRPNT_SHARP_CUTOFF_TO_ARE derives the former ARE input when its additional
weighted arithmetic readout and resolvent decomposition are supplied.

## Remaining proof obligations, not hidden axioms

- LocalDualityProvider: construct the continuous linear functional by
  multiplying bounded continuous tests by a compact cutoff, and prove
  the operator norm dominates the L1 norm on the inner compact interval.
- MovingAbelControl: prove the numerical normalized inequality from the
  actual sharp partial summation formula, including the continuous
  principal pole subtraction, fractional-cutoff remainder, bounded
  completion correction and the eventual small width.
- FixedAbscissaTailControl: prove the stated uniform L1 tail estimate from
  Abel summation and the subpolynomial bounds. The rate is explicit and its
  limit to zero is proved in the module.
- HarmonicAnalyticLift: construct the harmonic representative of the locally
  L1 Cauchy sequence, its holomorphic conjugate and correct Euler-product
  normalization. The zero exclusion theorem itself is a native proof target.
- ExactDirichletNormalization: match the actual centered completion to the
  existing PLSI Dirichlet harness, with nonzero anchor 2.
- LiteralDirichletIdentification: the registered primitive-GRH proposition
  is abstract and must match the literal Mathlib character predicate.
- DirichletDedekindBridgePackage: all three existing Dedekind-facing bridges
  remain hypotheses. In particular, abelian-over-Q does not by itself give
  all-field Dedekind RH.
- Existing selected Cayley forward/reverse conditions and exact family
  coverage, global/universal/local PLSI providers, HST and central-character
  unitarity.

The scalar contraction proof allows the current index in its prefix bound
and absorbs it by strong induction, without circular reasoning. For the
moving-abscissa estimate the continuous Abel formula is essential; treating
the principal pole integral as a discrete prime sum would be incorrect.

Only one new explicit axiom declaration is introduced: the user's standing
literal AHVRPNT input. None of the new analytic or cross-family providers is
given an axiom inhabitant. No new proof of RH/GRH or Ramanujan is asserted.
The prior master work pass remains scoped to its exact historical commit.
Native work-check and theorem-level audit are not final certification.
