# Conjectural closure of odd-zeta irrationality through the project endpoints

## Status and source boundary

This note accompanies
[ConjecturalClosureProject.lean](../OddZetaConditional/ConjecturalClosureProject.lean).
The source was prepared by static inspection against
randogelist/attack-on-stokes at
53305836bc92a68b2f8bb0c1341a8a2545462ce8. No local Lean, Lake, kernel audit,
hashing, native submission, or CI-state query was performed.

The user explicitly requested a conjecturized equivalence chain. Accordingly,
the new mathematical gaps are given names and retained as explicit theorem
arguments. This file does not establish those gaps. The new project module
declares no research axiom and changes neither CONJECTURE_ZETA_ODD nor the
actual irrationality goal. Existing imported external identity axioms and
existing selected endpoint axioms retain their original status.

## 1. The main chain and its genuinely new edges

Let $\mathcal I$ mean that every actual $\zeta(2k+1)$, $k\ge1$, is
irrational, and let $\mathcal U$ be the unchanged canonical Euler–Hankel
admission conjecture. The proposed full route is

$$
\begin{aligned}
\mathcal I
&\Longleftrightarrow \mathcal U\\
&\Longleftrightarrow \mathrm{AllSlopeQQRH}\\
&\Longleftrightarrow \mathrm{RH}\\
&\Longleftrightarrow \mathrm{primitive\ Dirichlet\ GRH}\\
&\Longleftrightarrow \mathrm{textbook\ Dirichlet\ GRH}\\
&\Longleftrightarrow \mathrm{finite\ Dirichlet\ factorization\ GRH}\\
&\Longleftrightarrow \mathrm{cyclotomic\ Dedekind\ RH}\\
&\Longleftrightarrow \mathrm{abelian\ over\ }\mathbb Q\mathrm{\ Dedekind\ RH}\\
&\Longleftrightarrow \mathrm{Dedekind\ RH\ for\ the\ selected\ family}\\
&\Longleftrightarrow \mathrm{GrandRHPlus\ for\ the\ actual\ selected\ family}\\
&\Longleftrightarrow \mathrm{global\ PLSI\ conservation}\\
&\Longleftrightarrow \mathrm{AHVRPNT\ resolvent\ exhaustion}\\
&\Longleftrightarrow \mathrm{finite\ prime\!-\!Laguerre\ subexponential\ growth}.
\end{aligned}
$$

GOAL_PROJECT_MASTER_CHAIN states these adjacent links. The equivalence
chain is conditional on the explicitly supplied bridges below. The native
HXY/Cayley branches, Dirichlet completion branches, and arithmetic
L²/Hardy/Gram/Jensen branches are additional theorem atlases.

### The three new odd-zeta bridge obligations

| Named input | Exact mathematical obligation | Why it is new |
|---|---|---|
| ConjecturalClosureCore.IrrationalityToCanonicalAdmission | For each $k\ge1$, irrationality of the actual value supplies admission in the fixed canonical root family | Existing analytic structure proves admission implies irrationality; completeness of this particular arithmetic family is additional |
| QQRHPrimitiveContentBridge | Native all-slope QQRH supplies actual integer CrossCheck witnesses for every odd weight and positive budget | QQRH does not currently bound the reduced denominators or common integer content of Euler–Hankel minors |
| CanonicalZeroConeBridge | Under $\mathcal U$, every actual zeta zero satisfies every benchmark-seven integer quadratic cone | Admission makes the arithmetic slopes cofinal, but does not itself establish native QQRH on those slopes |

For reduced adjacent roots $p_0/q_0,p_1/q_1$, write

$$
\Delta=p_1q_0-p_0q_1>0,\qquad
\gamma=\frac{\Delta}{q_0}.
$$

The forward bridge requires, from native AllSlopeQQRH,

$$
\forall k\ge1\ \forall B\ge1\ \exists J,n:\quad B\Delta_{k,J,n}<q_{0,k,J,n}.
$$

The reverse bridge requires, from $\mathcal U$, for every benchmark
section and every actual nontrivial zero $\rho$,

$$
0\le \Delta_{7,J,n}(\Im\rho)^2
-q_{0,7,J,n}\bigl(\Re\rho-\tfrac12\bigr)^2.
$$

These are statements about fixed project data, not unrelated proposition
parameters. The existing zero-cone theorem identifies the second assertion
with native QQRH at the arithmetic slope. Existing cofinal sampling then
gives all-slope QQRH. Conversely, the existing integer-cross-check
equivalence turns the first bridge into the original conjecture.

NativeClosureData stores these two research bridges and the separate
native identification RH iff AllSlopeQQRH. The latter is already a field
of the registered QQRH endpoint. Its existing proof of all-slope QQRH also
supplies CanonicalZeroConeBridge by direct specialization to the actual
arithmetic slopes, without using the conjecture argument. The helper
NATIVE_ZERO_CONE_BRIDGE_OF_ALL_SLOPE_QQRH proves this specialization.
Consequently, that selected branch needs no new zero-cone axiom. The
primitive-content bridge remains additional: the existing zero assertion
does not supply the denominator estimate.

The earlier quantitative proposal remains a more informative possible route
to the forward bridge: compare the actual finite Riesz cancellation defect
against the finite minimum of $\gamma/(1+\gamma)$, at prescribed depth and
tolerance. See [CZO_QQRH_ENDPOINT_RESEARCH.md](CZO_QQRH_ENDPOINT_RESEARCH.md).
The present qualitative bridge does not claim that estimate has been proved.

## 2. Existing native RH identity branches

CZO_NATIVE_IDENTITY_ATLAS composes the new CZO–RH link with the actual
project declarations in [ATierHXY.lean][hxy] and [ATierCayley.lean][cayley]:

- HXY_iff_nativeRH, for every pair of budgets;
- nativeRH_iff_banachExt;
- nativeRH_iff_hilbertRep;
- nativeRH_iff_holExt;
- golPhiZeroLoss_iff_nativeRH;
- zetaZeroLoss_iff_nativeRH;
- saturation_iff_nativeRH;
- unitEnergyPreservation_iff_nativeRH.

Their external roots are the existing axioms
ATierHXY.HXY_THREE_FUNCTION_SPACE_EQUIVALENCES and
ATierCayley.CAYLEY_RH_A_TIER_CLOSURE_ATLAS. The predicate symbols are the
ones exported by those source modules. The new code neither substitutes
an auxiliary Euler operator for a native Cayley object nor claims that
the external theorem stubs have newly been reverified.

## 3. The actual Dirichlet frontier stays open

[ATierableDirichletGRHIdentities.lean][dirichlet] supplies the existing
identity package, ATierableDirichletGRHIdentities.identities. Its closure
fields identify primitive GRH, textbook GRH, literal Dirichlet zero-line
data, finite factorization, three generalized Cayley criteria, and three
completed-pair slit/totality criteria.

The package also isolates the additional proposition

$$
\mathrm{frontier.generalizedCayleyLift}
\Longleftrightarrow
\bigl(\mathrm{RH}\Longrightarrow\mathrm{primitive\ Dirichlet\ GRH}\bigr).
$$

An inhabitant of generalizedCayleyLift is a further research premise.
It is not supplied by the closed identity package. With it, the existing
FrontierIdentityPackage.nativeRH_iff_primitiveGRH is a true iff and
CZO_DIRICHLET_IDENTITY_ATLAS attaches all ten closure nodes.

The project already gives alternative presentations of the same frontier:
golPhiCrossCayleyTransfer, zetaCrossCayleyTransfer,
firstCompletedLFactorNonzero, and fourCompletedLFactorsNonzero.
The existing conversion theorems can replace the generalized-lift input
with any one of these exact source predicates.

Its HVR presentation retains four actual fields:
divisorDecompositionAdapter, rhBaseAdapter, primitivePacketToGRHAdapter,
and relativePropagationFromBase. The theorem
CZO_IFF_PRIMITIVE_DIRICHLET_GRH_OF_HVR_PROPAGATION passes all four through
the source receiver. Relative propagation on its own is not promoted to
an RH-to-GRH lift.

## 4. Reusing the actual master package

MasterClosureData contains actual donor objects and providers:

- the Cayley structural identity package and selected Langlands family;
- a GlobalPLSIAdapter with exact actual-zero coverage;
- principal AHVR and AHVRPNT data;
- AHVRPNTFamilyExtension and WeightedArithmeticReadout;
- actual AutomorphicData;
- both-direction ArithmeticPLSIAlignment;
- GrandRHArithmeticSkeleton.EquivalenceConditions.

It contains no RH, PLSI-conservation, exhaustion, or finite-growth proof.
Its builder uses the already existing
[SoftATierExactPLSIMasterClosure.ExactMasterBridgePackage][master]:

    MasterClosureData.ofExistingMaster
      SoftATierExactPLSIMasterClosure.exactMasterBridgePackage

The result is the public existingMasterData. The already registered package
supplies globalAdapter, arithmeticData, arithmeticAlignment,
arithmeticEquivalence, ahvrpntExtension, and weightedReadout. The actual
exactAHVR and exactAHVRPNT selections are reused directly. No new arbitrary
family or replacement master-package axiom is introduced.

### The minimal remaining frontier for that exact selection

The selected exact family is
ExactATierableEndpointReuseAssembly.exactProjectLanglandsFamily.
Its associated Dedekind family is the literal
publishedTRCMDedekindFamily. The existing axiom

    ExactATierableEndpointReuseAssembly.trcmPositiveReductionEndpoint

already gives PositiveDedekindCayleyReduction from that published TR/CM
family into the selected Langlands family. Its Cayley package is the
endpoint of the existing
ATierableAxiomEndpoints.cayleyStructuralEndpointPackage.

ExistingMasterFrontierData therefore needs only these three additional axes:

1. The existing Dirichlet package's generalizedCayleyLift.
2. DirichletDedekindBridgePackage from that package's finite-factorization
   predicate to the exact published TR/CM Dedekind family.
3. DedekindSubfamilyEmbedding from that exact Dedekind family to the exact
   selected Langlands family.

The second item retains the project's three explicit Dedekind-facing
comparisons: finite factorization with cyclotomic RH, cyclotomic with
abelian-over-$\mathbb Q$ RH, and abelian-over-$\mathbb Q$ RH with the
selected Dedekind node. Its predicate fields must be interpreted using
the intended actual project data; replacing them with convenient unrelated
propositions would not realize the mathematical bridge.

The third item is an actual embedding of field indices with zero
preservation. It is not replaced by a bare implication between target
propositions.

The builder ExistingMasterFrontierData.fullChain uses exactly

    FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_POSITIVE_REDUCTION
      existingCayleyPackage existingPositiveReduction newEmbedding

followed by

    FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN
      existingCayleyPackage existingDirichletPackage
      newDirichletDedekindBridge dedekindGrandChain newGeneralizedLift.

The derived theorem ExistingMasterFrontierData.nativeRH_iff_family is the
native-to-family input used by the PLSI, exhaustion, and finite-arithmetic
atlases. The signatures are in
[DedekindGrandRHFullChain.lean][dedekind-chain] and
[DirichletDedekindGrandRHChain.lean][full-chain].

### A different registered Dedekind endpoint must not be silently substituted

ATierableAxiomEndpoints.dedekindRHEndpointPackage.family is a separately
selected family. It is not definitionally the published TR/CM family
used by the exact master package.

To select that separate endpoint instead, retain
DirichletDedekindBridgePackage for its actual family and additionally
supply PositiveDedekindCayleyReduction and DedekindSubfamilyEmbedding
between that family and the intended Langlands family. The same full-chain
constructors then apply. Its existing endpoint field supplies Dedekind RH
only for its own family. No family identification follows merely from the
similar endpoint names.

## 5. What the actual analytic receivers add

With the native-to-family bridge visible, the new code composes existing
proof receivers:

| New theorem | Actual existing receiver |
|---|---|
| CZO_IFF_MASTER_PLSI | PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH |
| CZO_IFF_MASTER_AHVRPNT_EXHAUSTION | AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI |
| CZO_IFF_MASTER_FINITE_ARITHMETIC | PLSI_IFF_FINITE_PRIME_LAGUERRE_BOUND |
| CZO_MASTER_CAYLEY_QQRH_ATLAS | PLSI_GLOBAL_CAYLEY_QQRH_EQUIVALENCE_ATLAS |
| CZO_MASTER_L2_HARDY_GRAM_JENSEN_ATLAS | GRAND_RH_ARITHMETIC_ATLAS, with its L2AtlasConditions |
| CZO_MASTER_HVR_SATAKE_ATLAS | GLOBAL_PLSI_IFF_GLOBAL_LOCAL_OF_HVR_TRANSPORT and GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN |

The AHVRPNT readout retains the actual resolvent decomposition and its
ordered cutoff limits. The finite arithmetic criterion retains the actual
prime–Laguerre statistic, zero reflection, exponential truncation error,
Taylor obstruction from an actual zero, and reverse zero-free Taylor
control. The L², Hardy, Gram, and Jensen obligations are still separate
fields of the actual L2AtlasConditions.

The HVR–Satake branch needs the actual cofinal moment transport and central
character unitarity. Its final node is
GrandRHPlus **and** Ramanujan. No equivalence between CZO and Ramanujan
alone is asserted.

## 6. Sharp AHVRPNT is a distinct optional closure

The standing axiom
AHVRPNTSharpCutoff.ahvrpntUnconditional inhabits the literal
AHVRPNT_UNCONDITIONAL reconstruction statement. Its source theorem
AHVRPNT_SHARP_CUTOFF_TO_GRH also requires CharacterSharpCutoffProviders
for every primitive character. These providers contain duality, moving
Abel control, fixed-abscissa tail control, harmonic lifting, and exact
normalization.

The new optional SharpClosureData retains all those providers and an
exact identification between PoissonLelong.PrimitiveDirichletGRH and the
selected identity package's primitiveGRH. The project already has
LiteralDirichletIdentification for its registered package in
[AHVRPNTSharpCutoffMaster.lean][sharp-master].

To obtain a true iff with sharp reconstruction, the new named
SharpReconstructionReverseBridge additionally asserts

$$
\mathrm{literal\ primitive\ Dirichlet\ GRH}
\Longrightarrow
\mathrm{AHVRPNT\_UNCONDITIONAL}.
$$

As a standalone analytic implication this is a separate OPEN bridge; it
is not inferred from the source theorem with the opposite direction.
In the selected admitted layer, however, the already standing
ahvrpntUnconditional axiom supplies its conclusion directly, so it fills
the reverse bridge without another axiom. CZO_IFF_SHARP_AHVRPNT still
requires the primitive identification, all character providers, and the
Dirichlet generalized lift. In particular, reusing the standing endpoint
does not eliminate the analytic provider requirements of the forward
sharp-reconstruction-to-GRH theorem.

## 7. Existing admitted inputs used or made attachable

The source names remain visible:

- ATierableAxiomEndpoints.qqrhEndpoint, with its native RH identification;
- ATierHXY.HXY_THREE_FUNCTION_SPACE_EQUIVALENCES;
- ATierCayley.CAYLEY_RH_A_TIER_CLOSURE_ATLAS;
- ATierGrandRHStructural.cayleyAxiomEndpointPackage;
- ATierableDirichletGRHIdentities.identities;
- ATierableAxiomEndpoints.hvrResolventEndpoint,
  principalAHVREndpoint, and principalAHVRPNTEndpoint through the actual
  master selection and HVR transport;
- PublishedTRCMDedekindAdapter.publishedEndpointPackage;
- ExactATierableEndpointReuseAssembly.trcmPositiveReductionEndpoint;
- SoftATierExactPLSIMasterClosure.exactMasterBridgePackage;
- the separately selected
  ATierableAxiomEndpoints.dedekindRHEndpointPackage, subject to the actual
  family bridges described above;
- AHVRPNTSharpCutoff.ahvrpntUnconditional, subject to its provider and
  optional reverse-closure obligations.

The separate HVR research module handles the native five-endpoint batch
and actual odd-zeta scalar HVR packets. This project module does not
duplicate that branch.

The resulting chain is deliberately replaceable: each named new bridge
can later be proved without changing the arithmetic anchor or renaming
the actual donor predicates. The conditional theorems state what follows
once those bridges are supplied; they do not upgrade conjectural or
historical inputs to newly established results.

[hxy]: https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/langlands-assembly/LanglandsAssembly/ATierHXY.lean
[cayley]: https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/langlands-assembly/LanglandsAssembly/ATierCayley.lean
[dirichlet]: https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/langlands-assembly/LanglandsAssembly/ATierableDirichletGRHIdentities.lean
[master]: https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/langlands-assembly/LanglandsAssembly/SoftATierExactPLSIMasterClosure.lean
[dedekind-chain]: https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/langlands-assembly/LanglandsAssembly/DedekindGrandRHFullChain.lean
[full-chain]: https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/langlands-assembly/LanglandsAssembly/DirichletDedekindGrandRHChain.lean
[sharp-master]: https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffMaster.lean
