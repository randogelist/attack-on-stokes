import LanglandsAssembly.PLSIAxiomaticMaster
import LanglandsAssembly.GrandRHArithmeticSkeletonAudit
import LanglandsAssembly.PoissonLelongTopLevel
import LanglandsAssembly.ATierableAxiomEndpointsAudit
import LanglandsAssembly.ATierableDirichletGRHAudit
import LanglandsAssembly.ATierCayleyAudit
import LanglandsAssembly.ATierHXYAudit
import LanglandsAssembly.Audit
import LanglandsAssembly.DedekindGrandRHBridgeAudit
import LanglandsAssembly.GrandRHEquivalencesAudit
import LanglandsAssembly.HypothesizedAudit
import LanglandsAssembly.PotentiallyATierableGrandRHClosureAudit
import LanglandsAssembly.PotentiallyATierableUniversalClosureAudit
import LanglandsAssembly.SoftATierClosureContractAudit
import LanglandsAssembly.SoftATierGrandRHClosureAudit
import LanglandsAssembly.SoftATierGrandRHInvestigationAudit
import LanglandsAssembly.SoftATierUniversalClosureAudit
import LanglandsAssembly.UniversalGrandDedekindAudit

/-!
# Langlands Assembly

Compiler-facing aggregate with deliberately separated evidence layers:

* `ATierableAxiomEndpoints` copies the exact project interfaces for QQRH, both
  HVR endpoints, principal AHVR, principal AHVRPNT, H_XY, the Cayley closure
  and structural packages, the Dirichlet-GRH identity atlas, and selected-family
  Dedekind RH into one visible A-Tierable axiom registry. `GRAND_RH_PLUS` is
  excluded from that input batch.
* `ATierableDirichletGRHIdentities` records the recovered proposition-level
  equivalences among primitive Dirichlet GRH, textbook all-character GRH,
  Dirichlet zero localization, finite Dirichlet factorization, generalized
  Cayley criteria, completed-pair criteria, and the equivalent descriptions of
  the sole RH-to-GRH frontier. It contains no inhabitant of that frontier.
* `DirichletDedekindGrandRHChain` packages the eight-node candidate route
  `RH ↔ primitive GRH ↔ textbook GRH ↔ finite factorization ↔ cyclotomic DRH ↔`
  `abelian/Q DRH ↔ all-field DRH ↔ GRAND_RH_PLUS`. The first three transitions
  use the copied identity atlas; the three Dedekind-facing transitions remain
  explicit B-Tier bridge fields.
* `ATierHXY` is a lightweight external-theorem adapter for the exact audited
  FIX6 `HXY_THREE_FUNCTION_SPACE_EQUIVALENCES` source root. It derives `H00`
  definitionally as `HXY 0 0` and keeps its external dependency visible through
  `ATierHXYAudit`.
* `ATierCayley` records the exact Cayley RH-equivalence atlas without asserting
  any Cayley criterion.
* `ATierGrandRHStructural` exposes the pointwise Cayley and slope identities as
  one named `CayleyAxiomEndpointPackage`. The copied endpoint registry carries
  that exact package, and the Dedekind bridge projects its structural identities
  from the registered package.
* `GrandRHEquivalences` uses the Cayley structural package to prove the family
  all-slope, cofinal-slope, Cayley-zero-loss, Cayley-saturation, and unit-energy
  equivalence atlases.
* The copied endpoint layer registers the exact family-wide `DEDEKIND_RH`
  proposition as a selected-family axiom endpoint; its dependency remains
  visible in the audits.
* `PotentiallyATierableGrandRHClosure` isolates the desired Soft-A theorem
  shape. Its selected condition package contains only a Dedekind family, a
  Langlands family, and a positive Dedekind Cayley reduction. Neither
  `DEDEKIND_RH` nor `GRAND_RH_PLUS` is a field. The capstone therefore has the
  exact conditional type
  `DEDEKIND_RH selectedDedekindFamily → GRAND_RH_PLUS selectedLanglandsFamily`.
* `SoftATierGrandRHClosure` packages the resulting formal investigation
  properties. From the same Dedekind-RH premise it exports GrandRH-plus,
  all-slope and cofinal-slope family QQRH, Cayley zero loss, Cayley saturation,
  and unit-energy preservation in one audited proposition-level capstone.
* `SoftATierGrandRHInvestigation` makes the four constructive forward routes
  interchangeable through the exact Cayley-transport node. It exports a
  proof-carrying certificate only after a Dedekind-RH argument is supplied and
  keeps reverse embedding, same-family Riemann specialization, and the
  cross-character Dirichlet lift as separate optional investigation layers.
* `PotentiallyATierableUniversalClosure` extends that first edge with the
  minimal Grand-to-Universal Cayley transport. Its generic root has the exact
  conditional-formal-closure type
  `DEDEKIND_RH K → UNIVERSAL_RH_PLUS U`. Optional reverse embeddings are
  separated into a stronger full-equivalence condition package.
* `SoftATierUniversalClosure` is the named Soft A-Tier capstone. It preserves
  Dedekind RH as an explicit premise while exporting Universal-RH-plus,
  universal Cayley zero loss, GrandRH-plus, both family QQRH forms, Cayley zero
  loss, saturation, and unit-energy preservation. A separate optional atlas
  records the three RH-level and five Cayley-normal equivalences without
  asserting unconditional truth of any RH node.
* `SoftATierClosureContract` freezes the research-facing closure object. Its
  investigation package contains only the potentially A-Tierable forward
  conditions and a term deriving the formal property bundle from an explicit
  Dedekind-RH premise. Named projections expose each Universal, Grand, QQRH,
  Cayley, saturation, and unit-energy endpoint without introducing a direct RH
  target axiom. Reverse conditions appear only in the optional replacement
  equivalence atlas.
* `DedekindGrandRHBridge` reduces GrandRH-plus to Dedekind RH and back under two
  explicit B-Tier interfaces: positive Cayley-defect reduction and exact
  zero-preserving Dedekind subfamily embedding. The selected bridge uses the
  same Dedekind family as the registered endpoint.
* `DedekindGrandRHStrengthening` identifies the exact reduced middle node
  `FamilyCayleyZeroLoss ↔ DedekindCayleyZeroLoss`, factors the original positive
  reduction through a minimal transport structure, and supplies stronger
  matching-real-part, literal-zero-cover, and finite positive-decomposition
  routes to the same equivalence.
* `DedekindGrandRHFullChain` packages the complete adjacent equivalence chain
  `DEDEKIND_RH ↔ DedekindCayleyZeroLoss ↔ FamilyCayleyZeroLoss ↔ GRAND_RH_PLUS`,
  exposes every link simultaneously, and derives the endpoint equivalence by
  composition rather than by a separate hidden shortcut.
* `UniversalGrandRHBridge` introduces `UNIVERSAL_RH_PLUS`, reduces it to
  `UniversalCayleyZeroLoss`, and proves that the Universal/Grand RH equivalence
  is exactly the reduced cross-family Cayley bridge.
* `UniversalGrandDedekindAxioms` registers that Universal/Grand Cayley bridge as
  one visible A-Tierable project axiom over the selected Grand family. It then
  reuses the existing B-Tier Grand/Dedekind package and copies the full six-node
  chain
  `UNIVERSAL_RH_PLUS ↔ UniversalCayleyZeroLoss ↔ FamilyCayleyZeroLoss ↔`
  `GRAND_RH_PLUS ↔ DedekindCayleyZeroLoss ↔ DEDEKIND_RH`.
  The three RH-level equivalence edges are derived by composition, not admitted
  as additional axioms.
* `DedekindGrandRHRiemannChain` distinguishes the unconditional logical shape
  of the one-way reduction
  `GRAND_RH_PLUS → RiemannHypothesis` from a genuine fifth equivalence node.
  The full five-node chain requires an explicit `DedekindRiemannEquivalence`,
  equivalently a projection to RH plus a reverse `RiemannToDedekindLift`.
  Once supplied, every fixed A-Tier `HXY X Y` node also joins the chain.
* `HypothesizedObjects` preserves the historical public names while sourcing
  the A-Tierable inputs from the copied registry. Its separate
  `GrandRHPlusPackage` remains a B-Tier target hypothesis for the older
  top-down connection package only.
* `EndpointConnections` derives the Riemann, H_XY, QQRH, Cayley, HVR, AHVR, and
  AHVRPNT consequences only after two explicit bridge hypotheses are supplied:
  selected-family GrandRH-plus specialization and principal-datum compatibility.

The open `NativeToLanglandsLift` remains an explicit argument. Successful
compilation checks these interfaces and audits; it does not create a new proof
of the external A-Tier roots, discharge the hypotheses, prove RH-to-GRH,
construct the Dedekind-facing bridges, prove Dedekind RH, prove Universal
RH-plus, or prove `LANGLANDS_COMPLETION` unconditionally.
-/
