import LanglandsAssembly.ATierCayleyAudit
import LanglandsAssembly.ATierHXYAudit
import LanglandsAssembly.Audit
import LanglandsAssembly.DedekindGrandRHBridgeAudit
import LanglandsAssembly.GrandRHEquivalencesAudit
import LanglandsAssembly.HypothesizedAudit

/-!
# Langlands Assembly

Compiler-facing aggregate with deliberately separated evidence layers:

* `ATierHXY` is a lightweight external-theorem adapter for the exact audited
  FIX6 `HXY_THREE_FUNCTION_SPACE_EQUIVALENCES` source root. It derives `H00`
  definitionally as `HXY 0 0` and keeps its external dependency visible through
  `ATierHXYAudit`.
* `ATierCayley` records the exact Cayley RH-equivalence atlas without asserting
  any Cayley criterion.
* `ATierGrandRHStructural` exposes the pointwise Cayley and slope identities as
  one named `CayleyAxiomEndpointPackage`. `HypothesizedObjects` carries that
  exact package in the common axiom-endpoint registry, and the Dedekind bridge
  projects its structural identities from this registered package.
* `GrandRHEquivalences` uses the Cayley structural package to prove the family
  all-slope, cofinal-slope, Cayley-zero-loss, Cayley-saturation, and unit-energy
  equivalence atlases.
* `HypothesizedObjects` registers the exact family-wide `DEDEKIND_RH`
  proposition as a selected-family axiom endpoint through
  `DedekindRHEndpointPackage`; its dependency remains visible in the audits.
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
* `DedekindGrandRHRiemannChain` distinguishes the unconditional logical shape
  of the one-way reduction
  `GRAND_RH_PLUS → RiemannHypothesis` from a genuine fifth equivalence node.
  The full five-node chain requires an explicit `DedekindRiemannEquivalence`,
  equivalently a projection to RH plus a reverse `RiemannToDedekindLift`.
  Once supplied, every fixed A-Tier `HXY X Y` node also joins the chain.
* `HypothesizedObjects` also contains the five explicit B-Tier native endpoint
  inhabitants used by the conditional `LANGLANDS_COMPLETION` assembly.
* `GrandRHPlusPackage` supplies one selected abstract Langlands family together
  with an explicit `GRAND_RH_PLUS` hypothesis.
* `EndpointConnections` derives the Riemann, H_XY, QQRH, Cayley, HVR, AHVR, and
  AHVRPNT consequences only after two explicit bridge hypotheses are supplied:
  selected-family GrandRH-plus specialization and principal-datum compatibility.

The open `NativeToLanglandsLift` remains an explicit argument. Successful
compilation checks these interfaces and audits; it does not create a new proof
of the external A-Tier roots, discharge the hypotheses, prove Dedekind RH, or
prove `LANGLANDS_COMPLETION` unconditionally.
-/
