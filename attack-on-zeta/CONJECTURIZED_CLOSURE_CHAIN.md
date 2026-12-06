# Conjecturized odd-zeta closure through the project endpoints

Date: 6 December 2026  
Branch: main  
Target: B-Tier  
Anchor: CONJECTURE_ZETA_ODD  
Goal: every actual zeta(2k+1), k >= 1, is irrational

## 1. The closure being built

The requested object is a succession of equivalent goal nodes, with explicit
conjectural bridges wherever an implication has not been established. The
canonical conjecture is unchanged. The actual all-odd goal is not replaced
by an approximation predicate and is not declared as a new axiom.

Write G for all-odd irrationality, C for CONJECTURE_ZETA_ODD, and Q for the
project's literal native all-slope QQRH predicate. The arithmetic core is

\[
\boxed{
G\iff\text{uniform factorial separation}
\underset{C0}{\iff}C
\iff\text{canonical score saturation}
\iff\text{canonical GP admission}
\iff\text{cofinal arithmetic slopes}.
}
\]

C0 is the new reverse-completeness conjecture for the fixed canonical
Euler--Hankel family. The forward implication C -> G was already constructed.
The existing factorial characterization concerns the actual zeta values.
The score and slope nodes compute the same canonical rational roots.

The project branch is a literal conjunction of thirteen adjacent
equivalences in `GOAL_PROJECT_MASTER_CHAIN`:

1. All odd zeta values are irrational.
2. CONJECTURE_ZETA_ODD.
3. Native all-slope QQRH.
4. Literal Mathlib RiemannHypothesis.
5. The selected identity atlas's primitive Dirichlet GRH.
6. Its textbook Dirichlet GRH.
7. Its finite-factorization Dirichlet GRH.
8. The selected chain's cyclotomic Dedekind RH.
9. Its abelian-over-Q Dedekind RH.
10. Dedekind RH for the exact published totally-real/CM family.
11. GrandRHPlus for the exact project Langlands family.
12. Global PLSI spectral conservation for that family's actual adapter.
13. AHVRPNT universal resolvent exhaustion for the selected weighted readout.
14. The finite prime--Laguerre arithmetic bound for the selected arithmetic data.

This chain is conditional on the named bridge inputs below and on the
project's already registered axiom packages. It is not a theorem asserting
that these open arithmetic, analytic, or coverage inputs are proved.

## 2. Keep the arithmetic content finite and literal

For adjacent canonical roots p0/q0 < p1/q1 in lowest terms, put

\[
\Delta=p_1q_0-p_0q_1,\qquad
\gamma=q_1(\rho_1-\rho_0)=\frac{\Delta}{q_0}.
\]

The finite witness is exactly

\[
B\Delta<q_0.
\]

Accordingly `QQRHPrimitiveContentBridge` requires native all-slope QQRH
to produce actual integer `CrossCheck` witnesses for every weight and
budget. It is not a predicate about some freely selected rational family.

The generic reverse bridge `CanonicalZeroConeBridge` requires the actual
zeta zeros to satisfy every integer cone associated with the fixed
seventh-zeta benchmark. With canonical slope cofinality, this returns QQRH.
The generic theorem keeps both directions explicit:

\[
C\underset{\text{zero cones + primitive content}}{\iff}Q.
\]

In the opt-in selected assembly, the existing
`ATierableAxiomEndpoints.qqrhEndpoint.allSlope` already supplies all those
cones. Therefore no additional zero-cone axiom is introduced.

The underlying finite Riesz-to-content proposal remains a useful candidate
for replacing the primitive-content input. If E_N is an actual finite
Riesz/Bernstein cancellation defect for a fixed completion and cutoff, put
e_N=E_N/(1+E_N). A sufficient quantitative bridge would compare it with

\[
a_k(N)=\min_{J+n+1\le N}\frac{\gamma_{k,J,n}}{1+\gamma_{k,J,n}}
\]

through

\[
a_k(N)\le A_k\left(e_N+\frac1{N+1}\right).
\]

This signed estimate remains OPEN. Positivity or convergence of real
approximation errors alone does not prove it. Its integer-minor formulation,
and the positive-degree-growth obstruction for fixed k >= 2, remain in
the [earlier endpoint map](calibration/CONJECTURE_ZETA_ODD_PROJECT_LINKS.md).

## 3. New bridge axioms in the opt-in assembly

The parameterized Core, Project, Spectral, and HVR modules declare no new
research axioms. The HVR module imports the existing `SoftAxioms` layer;
that inherited dependency is retained.

Exactly eight new inhabitants are declared in `ConjecturalClosureAdmitted`.
They are separate so any one can later be replaced by a proof without
changing the goal or silently modifying another edge.

| Label | Lean axiom | Exact role |
|---|---|---|
| C0 | `canonicalCompleteness` | Each actual irrational odd zeta admits the fixed canonical Hankel family |
| C1 | `qqrhPrimitiveContent` | Native all-slope QQRH yields uniform actual integer cross-checks |
| H1 | `nativeHVRTransfer` | The five registered native endpoints yield matched scalar HVR packets for the actual mixed circle energies |
| D1 | `generalizedCayleyLift` | Inhabit the existing RH-to-primitive-Dirichlet-GRH frontier |
| D2 | `dirichletDedekindBridge` | Supply the existing cyclotomic, abelian, and selected Dedekind identifications |
| D3 | `dedekindSubfamilyEmbedding` | Embed the exact published TR/CM family into the exact selected Langlands family |
| S1 | `sharpAnalyticClosure` | Supply all five actual sharp-AHVRPNT analytic provider families |
| S2 | `sharpPrimitiveIdentification` | Identify literal primitive Dirichlet GRH with the selected identity atlas's primitive node |

These are different kinds of obligations. C0 and C1 concern canonical
arithmetic admission. H1 is an actual packet readout. D1--D3 are the existing
project's cross-character and family-transfer frontiers. S1 packages concrete
analysis; S2 binds an external identity node to a literal normalized statement.
No independent proof of these new inhabitants is asserted.

The thirteen-edge master chain uses C0, C1, and D1--D3. H1 adds the
independent historical-HVR route, while S1--S2 add the sharp-AHVRPNT route.
Thus the eight-axiom file is an extensible assembly, rather than a claim
that every theorem needs every new input.

The pointwise C0 statement is

```lean
∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) →
  AdjacentAdmission (OddZetaEulerHankel.hankelRoot k)
```

Its factorial-separation form is proved equivalent as a hypothesis.
There is also an unconditional accounting identity

\[
C\iff\bigl(G\land\text{canonical completeness}\bigr).
\]

This identity exposes the additional content. It does not assert completeness.

## 4. Existing project axioms actually reused

The selected objects come from the original project registries. They are
not replaced by newly declared copies carrying the same labels.

| Existing source input | Place in the chain |
|---|---|
| `ATierableAxiomEndpoints.qqrhEndpoint` | Literal RH/QQRH identification, assumed all-slope QQRH, and actual zero-cone specialization |
| `hvrBernsteinEndpoint` | One of the five native data inputs to H1 |
| `hvrResolventEndpoint` | Native HVR resolvent input, also used in the master Satake route |
| `principalAHVREndpoint` | Principal arithmetic Hilbert data |
| `principalAHVRPNTEndpoint` | Principal reconstruction data for the exact weighted-readout master |
| `ATierHXY.HXY_THREE_FUNCTION_SPACE_EQUIVALENCES` | H_XY, Banach extension, Hilbert representation, and holomorphic extension |
| `ATierCayley.CAYLEY_RH_A_TIER_CLOSURE_ATLAS` | GolPhi/zeta zero loss, saturation, and unit-energy preservation |
| `ATierGrandRHStructural.cayleyAxiomEndpointPackage` | The exact structural Cayley identities for selected families |
| `ATierableDirichletGRHIdentities.identities` | The existing Dirichlet closure and frontier atlas |
| `PublishedTRCMDedekindAdapter.publishedEndpointPackage` | The selected published TR/CM family |
| `ExactATierableEndpointReuseAssembly.trcmPositiveReductionEndpoint` | The already registered positive Dedekind-to-Langlands direction |
| `SoftATierExactPLSIMasterClosure.exactMasterBridgePackage` | Actual PLSI, resolvent readout, arithmetic, L2, local Satake, and universal transport fields |
| `AHVRPNTSharpCutoff.ahvrpntUnconditional` | The standing literal sharp reconstruction input |
| Existing `SoftAxioms` phase/circle/Jensen and primitive-GRH inputs | The historical scalar HVR soundness receiver |

An external identity atlas remains an external axiom dependency in this
package. Source reuse does not certify the copied historical theorem.

The published TR/CM family is selected because it is exactly the family used
by the existing positive-reduction and master packages. The separate
`dedekindRHEndpointPackage.family` is not silently identified with it.

## 5. Three actual-goal closure routes

### Route Q: shortest project closure

\[
\text{registered QQRH input}
+\text{C1 primitive-content transfer}
\Longrightarrow C\Longrightarrow G.
\]

Public theorem:

```lean
ALL_ODD_ZETA_FROM_QQRH_PROJECT_AXIOM :
  ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)
```

Its source proof does not use C0, the HVR transfer, D1--D3, S1--S2, or a
direct CZO axiom. The intended custom dependency pair is the existing
`qqrhEndpoint` and new `qqrhPrimitiveContent`; a matching native axiom
readout is required before reporting that as observed compiler evidence.

### Route H: actual historical scalar packet

H1 receives the actual `NativeEndpointBatch`, including all five registered
native inputs. It produces packets F_k with subexponential row variation
and exact zeroth-cell readout

\[
\|F_k(m,0)\|=\sqrt{\operatorname{mixedEnergy}_k(m)}.
\]

The existing Jensen and scalar-HVR receiver then gives G:

```lean
ALL_ODD_ZETA_FROM_HVR_PROJECT_AXIOMS
```

This path keeps the actual phase, circle, and energy data. In the selected
assembly, H1 and the actual batch also supply C -> matched HVR packets, so
no redundant new canonical-to-HVR axiom is declared. Together with C0:

\[
G\iff C\iff\text{uniform actual historical HVR readouts}.
\]

### Route S: sharp AHVRPNT

S1 supplies local duality, moving-Abel control, fixed-tail control, harmonic
analytic lifting, and exact Dirichlet normalization. The existing sharp
AHVRPNT theorem yields literal primitive Dirichlet GRH. S2 identifies that
literal conclusion with the selected identity atlas's primitive node.
Its existing projection gives native RH, then native QQRH; C1 finishes.

```lean
ALL_ODD_ZETA_FROM_SHARP_AHVRPNT_PROJECT_AXIOM
```

The selected sharp reverse implication uses the already assumed standing
sharp-AHVRPNT inhabitant. It is not claimed to be a new reconstruction
theorem proved from GRH. The generic `SharpClosureData` keeps the reverse
bridge explicit for future replacement.

Sharp AHVRPNT and AHVRPNT universal resolvent exhaustion are different
nodes. Their actual providers and normalized data are retained separately.

## 6. Further project equivalence branches

### H_XY and native Cayley

Under the native bridge record, C and therefore G under C0 are equivalent
to every selected H_XY budget, BanachExt, HilbertRep, HolExt, GolPhi Cayley
zero loss, zeta Cayley zero loss, GolPhi saturation, and GolPhi unit-energy
preservation. The existing external equivalence roots supply these edges.

### Dirichlet identities

D1 adjoins the actual primitive/textbook/finite-factorization GRH atlas,
generalized Cayley loss/saturation/unit-energy criteria, completed-pair
slit-theta zero exclusion, total logarithmic derivative, and total Cayley
observable. The HVR propagation version retains all three existing adapters:
divisor decomposition, native-RH base readout, and primitive-packet readout.

### L2, Hardy, Gram, Jensen

The existing selected master already has `arithmeticAtlasConditions`.
No new L2 package axiom is added. With the same family bridge:

\[
G\iff
\text{uniform inverse-energy criterion}
\iff\text{Hardy approximation}
\iff\text{Gram closure}
\iff\text{Jensen closure}.
\]

Each condition is evaluated on the master's actual arithmetic data and its
datum type. These are not new labels for an arbitrary proposition.

### Local Satake and universal-family enlargement

The selected master's existing HVR transport, local PLSI adapters, and
central-character unitarity justify

\[
G\iff
\bigl(\mathrm{GrandRHPlus}_{F}\land\mathrm{Ramanujan}_{S}\bigr).
\]

The existing Grand-to-universal transport likewise gives

\[
G\iff
\bigl(\mathrm{GrandRHPlus}_{F}\land
      \mathrm{UniversalRHPlus}_{U}\bigr).
\]

The conjunctions are intentional. A reverse implication from Ramanujan
alone or the larger universal node alone is not supplied by these arrows.
The selected family, local Satake data, and universal family are the actual
objects in the existing master package.

## 7. GP/GGH spectral branch

The new rational packet model computes actual finite moments:

\[
m(P)=\sum_i\lambda_iw_i,\qquad
d(P)=\sum_i(1-\lambda_i)w_i=1-m(P),
\quad
0\le\lambda_i\le1,\quad \sum_iw_i=1.
\]

For the canonical one-atom packet, the atom is the actual GP optimum
sigma=1/(1+gamma). Hence

\[
C\iff\text{canonical GP saturation}
\iff\text{canonical packet defect nullity}.
\]

A specified donor packet family P can be attached through two signed
comparisons. The preferred `BudgetedDefectTransport P F G` also fixes
finite depth maps, requiring J+n+1 <= F_k(i) and i <= G_k(J+n+1).
Under that transport and C0:

\[
G\iff\text{donor packet defect nullity}.
\]

The basic strict multiplicative transport cannot accommodate a donor packet
with exactly zero finite defect, because each canonical finite defect is
positive. The companion note records a more flexible OPEN comparison with
vanishing slack.

Actual GGH/Spine normal mass still requires calibration to its real residual,
operator, and spectral packet data. A measure-one assertion does not select a
prescribed zeta-encoded trace automatically.

### A further explicit closure to the actual MMSM interface

The continuation now supplies a standalone conditional candidate using
the actual `BTierLeanTreeMirror.MMSM` definitions:

\[
G\underset{C0}{\iff}C
\iff\text{canonical GP admission}
\underset{F,R}{\iff}\text{all finite-section coverage}
\underset{\text{native inputs}}{\iff}\mathrm{MMSM}(D,\mu,M).
\]

Here finite-section coverage means, for every dimension/domain cell i,
positive viscosity nu, and horizon m,

\[
\sup_N\mu_i\bigl(\mathrm{finiteTraces}(W_{i,\nu},c_{i,\nu},m,N)\bigr)=1.
\]

The two named OPEN inputs are
`CanonicalGPToFiniteWindowMass` and `FiniteWindowMassToCanonicalGP`.
The first turns a sufficiently strong finite GP certificate into an
actual section of mass above any prescribed r < 1, within a supplied
native budget cap. The second extracts a finite canonical GP certificate
of bounded shift/degree from a selected native mass test. These are
numeric finite-output laws, not an assumed equivalence of unnamed goals.
They permit finite section mass equal to one.

The exact native hypotheses are preserved: a probability law for each
case, native soundness for every cell, measurable admitted and finite
trace sets, and exact trace-image realization. The underlying MMSM
interface accepts general supplied laws and models. The intended fixed
Gaussian law and physical native models must still be instantiated; the
candidate constructs neither. Its conclusion is full selected mass,
not pointwise regularity for every prescribed datum.

The [MMSM bridge note](calibration/CZO_MMSM_FINITE_SECTION_CLOSURE.md)
gives the complete quantifiers and
[standalone candidate](calibration/candidates/ConjecturalMMSMFiniteSectionClosure.lean).
This adds no declared axiom to the eight-axiom assembly. It is outside
the current native target and requires an explicit combined package
dependency before elaboration. The current worker result cannot verify it.

## 8. Source map and evidence

| Module | Role |
|---|---|
| [ConjecturalClosureCore](OddZetaConditional/ConjecturalClosureCore.lean) | Actual goal, factorial completeness, CZO, GP and slope equivalences |
| [ConjecturalClosureSpectral](OddZetaConditional/ConjecturalClosureSpectral.lean) | Actual rational moments, defect nullity, finite-budget transport |
| [ConjecturalClosureProject](OddZetaConditional/ConjecturalClosureProject.lean) | Native and selected master endpoint chains with all arguments explicit |
| [ConjecturalClosureHVR](OddZetaConditional/ConjecturalClosureHVR.lean) | Matched historical scalar HVR packet branch |
| [ConjecturalClosureAdmitted](OddZetaConditional/ConjecturalClosureAdmitted.lean) | Eight named assumptions and actual selected project-axiom closures |
| [ConjecturalClosureWorkCheck](OddZetaConditional/ConjecturalClosureWorkCheck.lean) | Three actual-goal type guards and native axiom readouts |

Detailed companion notes:

- [Goal-chain research](calibration/CZO_CONJECTURAL_GOAL_CHAIN_RESEARCH.md).
- [Project-chain research](calibration/CZO_CONJECTURAL_PROJECT_CHAIN_RESEARCH.md).
- [GP and spectral-chain research](calibration/CZO_CONJECTURAL_GP_CHAIN_RESEARCH.md).

The earlier conjecture-only uniform implication passed native worker 1 at
42a9af5999d3b5adf003f981a67a9e2f2487303c. That evidence does not verify the
new conjectural chain.

The earlier attachment attempt at 5d0c565fac542b2a8f37fa565189eccae09246c8
failed on GP simplification and duplicate legacy/native declarations.
The repair at e9589cb24809632301b2ca0ce0a4a32f2a111519 compiled the GP module
and the forwarded endpoint modules, then exposed an inherited native HVR
packet module error. This conjectural-chain batch includes its narrowly scoped repair.
All these records remain tied to their own requests and source revisions.

The new fourteen-node chain was published at
[e782e93e96a4adb645305daa7ab7ab00315ba472](https://github.com/randogelist/attack-on-stokes/commit/e782e93e96a4adb645305daa7ab7ab00315ba472).
All fifteen files were read back exactly after publication.

The immutable worker-1 request is
`czo-chain-w01-e782e93e96a4-r1`, targeting
`+OddZetaConditional.ConjecturalClosureWorkCheck:leanArts`.
Its exact [native job](https://github.com/randogelist/test/actions/runs/47700504059/job/146243281891)
was observed queued after successful request validation. A single bound
log read returned no compiler log. Native execution and the compiler
result therefore remain unobserved. No background polling was performed.
The request, source, worker, target, and state are retained in
[CONJECTURIZED_CLOSURE_WORK01.json](calibration/CONJECTURIZED_CLOSURE_WORK01.json).

The new chain remains native-unverified conjectural source. A matching
native work pass would verify the stated conditional composition and
its axiom dependencies; it would not prove the conjectures, provide final
certification, admit a database theorem, or publish a binary.
