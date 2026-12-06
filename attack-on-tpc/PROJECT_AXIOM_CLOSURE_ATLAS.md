# TPC closure atlas from existing project axioms

Status: prepared conditional Lean source; native verification pending.
Branch: main. Package: attack-on-tpc. Assigned worker: leaner-e-12.

## 1. Active construction

Continue the existing TPC equivalence chain by importing the project's exact
endpoint objects and their existing admissions. The new modules declare no
new research axiom. Open analytical and shifted-pair inputs remain the
previously registered project axioms or explicit theorem arguments.

The new source is divided into four modules:

- [ConjecturalClosureExtensions.lean](AttackOnTPC/ConjecturalClosureExtensions.lean):
  finite and ordered Weil margins, moving quarter-gap scores, qualitative
  weighted correlation, and the stronger signed-arc branch.
- [ConjecturalClosureJoint.lean](AttackOnTPC/ConjecturalClosureJoint.lean):
  one numerical certificate coupling twin-trace closure and marked zero loss.
- [ConjecturalClosureLanglands.lean](AttackOnTPC/ConjecturalClosureLanglands.lean):
  the exact QQRH, HXY, PLSI, arithmetic-resolvent, Cayley, and finite-arithmetic
  endpoint attachments.
- [ConjecturalClosureProjectAxioms.lean](AttackOnTPC/ConjecturalClosureProjectAxioms.lean):
  inherited-axiom receivers, the combined closure network, and native
  dependency-report commands.

## 2. Consecutive qualitative TPC nodes

For an exact arithmetic readout, the existing chain is extended by:

$$
\begin{aligned}
\mathrm{TPC}
&\iff \text{trace growth}
\iff \text{unified certificate}
\iff \text{Gram certificate}\\
&\iff \text{TPC HXY closure}
\iff \text{moment-edge saturation}
\iff \text{finite Weil margin}\\
&\iff \text{actual Weil-readout margin}
\iff \text{ordered AHVRPNT Weil margin}
\iff \text{weighted tail exhaustion}.
\end{aligned}
$$

The actual Weil transport uses the literal AHVRPNT input, zero-kernel
summability, the Weil-band explicit formula, and principal-strip RH.
The source does not replace these with arbitrary arithmetic sequences.

Weighted tail exhaustion is the rate-free condition

$$
\forall R\in\mathbb N\;\exists N\in\mathbb N,\qquad
\sum_{n<R}w_A(n)<C_A(N),
$$

where

$$
w_A(n)=\operatorname{pairWeight}_A(n)\log n\log(n+2),
\qquad C_A(N)=\sum_{n<N-1}w_A(n).
$$

For the exact readout, one twin beyond each prefix adds a positive weight.
Conversely, an empty twin tail bounds every later correlation by that prefix.
Thus this node needs no prescribed density or growth rate.

The moving quarter-gap node is also attached using the existing logarithmic
dual test family and LOGARITHMIC_FINITE_DUAL_INVERSION. Its converse takes
CofinalUniformQuarterAccuracy explicitly. That moving-test accuracy is not
silently inferred from fixed-test AHVRPNT convergence.

## 3. Replace the former broad conjectures by existing admissions

The previous PrincipalReconstructionConjecture can now be supplied by:

| Existing project input | Actual use |
| --- | --- |
| AX01_CRITICAL_ANCHOR_SUMMABILITY | anchor_cutoff_limit gives the outer cutoff limit |
| AX02_FIXED_ANCHOR_WINDOW_MATCH | FIXED_ANCHOR_RATIO_READOUT gives normalized Abel matching |
| AX03_COFINAL_SHIFTED_SPECTRAL_PAIRS | Supplies the terminal pair node on that same anchor |

REGISTERED_RECONSTRUCTION_CONJECTURE and
REGISTERED_ORDERED_PROJECT_CONJECTURE instantiate the two earlier conjecture
interfaces. They do not use the two broad conjecture axioms introduced in the
earlier isolated work target.

AX01 also feeds zeroKernelSummable_of_anchor, connecting the fixed-anchor and
Weil routes. The separate AX_WEIL_ZERO_KERNEL_SUMMABILITY remains available for
the independent Weil receiver, which does not use AX02.

The ordered Weil receiver uses:

- ahvrpntUnconditional;
- AX_WEIL_ZERO_KERNEL_SUMMABILITY;
- AX_WEIL_BAND_EXPLICIT_FORMULA;
- the registered native QQRH endpoint, transported to PrincipalStripRH;
- AX_WEIL_COFINAL_SHIFTED_MARGIN.

These are existing source admissions. Their reuse is conditional theorem
assembly, not a new verification of those admissions.

## 4. Native QQRH and HXY really enter the reconstruction

The registered QQRHIdentification object contains an all-slope endpoint and
the RH equivalences. The new bridge proves:

$$
\text{principal-strip RH}
\iff \text{native all-slope QQRH}
\iff \text{native cofinal-slope QQRH}.
$$

REGISTERED_PRINCIPAL_STRIP_RH uses the actual registered allSlope field.
This supplies the RH premise of WEIL_EXACT_RATIO_READOUT without a fresh
principal-family coverage admission.

The exact registered native HXY package also yields the chain through its
Banach extension, Hilbert representation, and holomorphic extension predicates.
Those are the project's RH-side HXY predicates. The earlier TPC HXYClosure
remains its distinct normalized twin-trace predicate.

## 5. One quantitative certificate joins TPC to project zero loss

Let F be the exact selected LanglandsFamily. A probe is either the empty
probe or an actual marked zero of F. Set

$$
d_F(\varnothing)=0,\qquad
d_F(D,\rho)=|\Re\rho-\tfrac12|.
$$

Let U_A(R,X) be the existing unified trace margin. Define

$$
J_{A,F}(R,X,z)
=U_A(R,X)
-(R+1)(1+|T_A(X)|)\,d_F(z).
$$

The new JointProjectCertificate is

$$
\mathcal J(A,F):
\quad\forall R\;\exists X\;\forall z,\qquad J_{A,F}(R,X,z)\ge0.
$$

The empty probe retains the unified arithmetic requirement, even if the
selected family's marked zero set is empty. A fixed positive zero defect d
cannot be hidden by choosing a larger arithmetic cutoff: for R>1/d its
penalty exceeds 1+|T_A(X)| for every X.

The new proof bodies establish:

$$
\mathcal J(A,F)
\iff
\bigl(\mathrm{UnifiedTraceCertificate}(A)\land\mathrm{GrandRH}(F)\bigr).
$$

Under ExactRatioReadout A:

$$
\boxed{\mathcal J(A,F)\iff\mathrm{TPC}\land\mathrm{GrandRH}(F).}
$$

A supplied project GrandRH endpoint therefore yields

$$
\boxed{\mathrm{TPC}\iff\mathcal J(A,F).}
$$

This is the precise role of the project axioms in the new TPC-equivalent
node. The numerical certificate has two demands, and the registered
project endpoint supplies its zero-loss demand. Shifted-pair closure still
supplies its arithmetic demand.

## 6. The exact master family: PLSI, QQRH, Cayley, and arithmetic closures

The selected objects are those of
LanglandsAssembly.SoftATierExactPLSIMasterClosure.exactMasterBridgePackage.
Its family, PLSI adapter, arithmetic data, and weighted readout are reused
definitionally. The inherited master package carries the actual analytic
providers, matching maps, and transport hypotheses.

The same-family adjacent chain is:

$$
\begin{aligned}
\text{arithmetic resolvent exhaustion}
&\iff \text{PLSI spectral conservation}
\iff \mathrm{GrandRH}(F)\\
&\iff \text{all-slope family QQRH}
\iff \text{cofinal-slope family QQRH}\\
&\iff \text{Cayley zero loss}
\iff \text{Cayley saturation}
\iff \text{Cayley unit-energy preservation}.
\end{aligned}
$$

Its arithmetic alignment supplies another consecutive chain:

$$
\begin{aligned}
\mathrm{GrandRH}(F)
&\iff \text{arithmetic GrandRH}
\iff \text{inverse-energy closure}\\
&\iff \text{Hardy approximation}
\iff \text{arithmetic Gram closure}\\
&\iff \text{Jensen closure}
\iff \text{finite arithmetic bound}.
\end{aligned}
$$

The actual HVR-Satake transport also supplies the existing equivalence
between global PLSI conservation and global-plus-local conservation.

For each project node P in this atlas, the new joint attachment has the
explicit form

$$
\mathcal J(A,F)\iff\mathrm{TPC}\land P.
$$

In particular this is implemented for PLSI, arithmetic resolvent exhaustion,
finite arithmetic bounds, inverse energy, Hardy, Gram, Jensen, and
global-plus-local conservation. The QQRH/Cayley versions are provided by the
generic joint module.

TPC_IFF_REGISTERED_MASTER_JOINT consumes the master assembly's already
registered GrandRH endpoint. It leaves the entire numerical joint
certificate as a TPC-equivalent conjectural closure.

The inherited exact master receives its family endpoint through the published
TR/CM Dedekind endpoint package and the explicit positive Cayley reduction.
These are exact project packages with their own assumptions and evidence
status; their source names do not establish unconditional external results.

## 7. Additional admitted routes and their scope

The already registered AX_UNIVERSAL_RH_HVR_SHIFTED_PROVIDERS yields a second
Abel reconstruction and shifted-edge route, now using the native QQRH
principal-RH bridge. It supplies both an exact actualReadout chain and its
joint project certificate.

The signed minor-arc branch reuses AX_CLASSICAL_MINOR_ARC_PLUMBING and
AHVRPNT_TPC_SIGNED_MINOR_ARC_MARGIN. Its new exact equivalence is

$$
\text{signed minor-arc margin}\iff\text{positive linear correlation},
$$

under the circle identity and major-arc asymptotic. Positive linear
correlation implies the qualitative weighted-tail/TPC chain. Actual
PrimitiveDirichletGRH remains an explicit input to the registered signed
receiver. This stronger branch has no asserted converse from qualitative TPC.

The historical Hypothesized Universal/Grand/Dedekind package is recorded as
another route to principal-strip RH, using its existing literal-RH
specialization. Its selected families are not identified with the exact
master family.

Arithmetic Gram closure here is the number-theoretic master predicate.
Transport from the NSE GGH operator/flow theory would require a separate
object-matching construction.

## 8. Native work target and replacement order

The project-axiom target is:

    +AttackOnTPC.ConjecturalClosureProjectAxioms:leanArts

It imports the four new modules and asks the assigned leaner-e-12 worker for
dependency reports. It does not import the earlier broad
ConjecturalClosureAdmitted module.

Replacement can proceed independently along the actual source boundaries:

1. Replace inherited anchor summability and Abel/window matching admissions.
2. Replace the Weil-band analytic admission and recover its native readout.
3. Replace the actual shifted-pair/ordered-margin admission.
4. Replace exact-master PLSI, HVR transport, arithmetic alignment, and positive
   reduction provider fields without changing the joint-certificate theorem.
5. If using the stronger signed route, supply actual Dirichlet GRH and replace
   its classical and shifted-margin providers.

No new module is imported into AttackOnTPC.lean: QuarterFrontier already
imports that root, so the explicit work target preserves the acyclic graph.
Native compilation, a work pass, final certification, and discharge of the
inherited conjectures remain distinct evidence stages.

## 9. Continued chain: concrete projections and finite certificates

[PROJECTION_AND_FINITE_CERTIFICATE_CHAIN.md](PROJECTION_AND_FINITE_CERTIFICATE_CHAIN.md)
adds literal positive-cosine weighted L2 projections, exact capture at every
budget k >= N, prefix-relative capture schedules, and rational finite-window
moment certificates. The projection closure connects to this atlas through
the existing actual Weil margin and the exact master's joint certificate.

The extended receiver is
`+AttackOnTPC.ConjecturalProjectionAdmitted:leanArts`. Its one new admission
is classical Fourier L2 realization, with no arithmetic-growth field. Its
terminal witness consumes the existing shifted-margin admission. The
fixed-window and rational-certificate source adds no research axiom.
