# PLSI axiomatic master skeleton

Branch: langlands-angle. Package: langlands-assembly.
Native target: +LanglandsAssembly.PLSIAxiomaticMaster:leanArts.
Status: PREPARED_NOT_NATIVE_VERIFIED.

The repaired PLSI core and top-level module passed at
7813d0e7835f4bc640924bcb81573b206489e788, run 47526253353,
job 145693405602, exit 0. This extension requires separate evidence.

## Reused axiom inputs

The selected wrappers directly reuse the existing registry projections
A_TIERABLE_HVR_RESOLVENT_ENDPOINT, A_TIERABLE_PRINCIPAL_AHVR_ENDPOINT,
A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT and selectedFullEquivalenceConditions.
The Cayley structural identity and both forward/reverse cross-family bridges
are the existing visible selected condition dependencies. The registered
Dedekind RH axiom is accessible through a separate RegisteredDedekindCoverage
obligation, not an assumed identification of independently selected families.
No new axiom declarations or sorry terms are introduced. New hypotheses are
ordinary explicit conditions. Existing project axioms remain axioms.

## HVR–Satake cofinal transport (HST)

The exact HVR moments h_k satisfy 0 <= h_k <= 1 by the probability measure
on [0,1]. For every nonnegative admissible uniform global zero displacement
bound delta, require a fixed C >= 0 for each local packet and cofinally many k:

    (1/n) sum_j |alpha_j|^(2k) <=
       (1+C*h_k) exp(2*k*log(q)*delta).

Using all admissible bounds avoids an undefined supremum. The quantitative
receiving theorem derives log|alpha_j|/log(q) <= delta by taking logs and
contradicting cofinality. At delta=0, central-character unit product implies
every radius equals one. HST is a new open transport condition, not derived
from HVR itself. Actual Satake data and all-automorphic coverage are external.

## AHVRPNT resolvent exhaustion (ARE)

The critical trace is the ordinate pushforward of the PLSI zero divisor
restricted to b=0. The full resolvent is Re(F'(B)/F(B)).
The positive off-axis kernel is (B-b)/((B-b)^2+t^2) for b != 0 and b<B,
zero elsewhere. The exact anchor, integrability and Hadamard decomposition
are supplied in ResolventDecomposition. Positivity of atoms yields zero
defect iff the critical-line condition.

AHVRPNTFamilyExtension matches the existing principal AHVR zero measure and
principal AHVRPNT test statistics to a distinguished PLSI datum; reconstruction
at other indices is a new provider. WeightedArithmeticReadout records two
ordered limits: prime limit at each compact cutoff, then cutoff limit to the
noncompact resolvent weight. Uniqueness of limits derives equality of the
arithmetic limit with the critical trace integral. The new ARE hypothesis is
fullResolvent <= arithmeticLimit. It is equivalent to global conservation
under the providers; critical-line reconstruction alone is insufficient.

## Derived conditional skeleton

    finite prime-Laguerre bound <--> GRAND_RH (standard-L model)
      <--> GRAND_RH_PLUS (two-sided ArithmeticPLSIAlignment)
      <--> global PLSI conservation
      <--> family Cayley zero loss/saturation/unit-energy/all-slope/cofinal QQRH

    DEDEKIND_RH <--> UNIVERSAL_RH_PLUS <--> GRAND_RH_PLUS
      <--> global PLSI conservation <--> global+local PLSI conservation
      <--> GRAND_RH_PLUS AND RAMANUJAN_GL

    AHVRPNT exhaustion <--> global PLSI conservation

The joint equivalence uses HVR + HST + central-character unitarity.
The master capstone derives the joint conclusion from Dedekind RH or ARE,
under the explicit providers. Ramanujan alone does not imply Grand RH.
Prime-Laguerre alignment needs two-sided zero coverage and existing analytic
EquivalenceConditions. HVR Bernstein, classical H_XY and the Dirichlet atlas
remain side inputs; they are not artificially included as unused premises.

Key roots in LanglandsAssembly.PLSIAxiomatic:
- HVR_NORMALIZED_MOMENT_UNIT_INTERVAL
- HVR_SATAKE_QUANTITATIVE_DISPLACEMENT
- GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
- AHVR_RESOLVENT_DEFECT_NULL_IFF_CRITICAL_LINE
- AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI
- PLSI_IFF_FINITE_PRIME_LAGUERRE_BOUND
- PLSI_HVR_LANGLANDS_RAMANUJAN_MASTER_EQUIVALENCE
- REGISTERED_PLSI_HVR_MASTER_EQUIVALENCE
- REGISTERED_PLSI_AXIOMATIC_MASTER_CLOSURE

The local theorem covers unramified finite places, not all-place
temperedness. Abstract families still require actual automorphic coverage.
No unconditional target proof, final certification, database admission,
binary publication, provider pin change or project-goal change is claimed.
