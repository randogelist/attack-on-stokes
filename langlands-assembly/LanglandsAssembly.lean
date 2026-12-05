import LanglandsAssembly.ATierHXYAudit
import LanglandsAssembly.Audit
import LanglandsAssembly.HypothesizedAudit

/-!
# Langlands Assembly

Compiler-facing aggregate with deliberately separated evidence layers:

* `ATierHXY` is a lightweight external-theorem adapter for the exact audited
  FIX6 `HXY_THREE_FUNCTION_SPACE_EQUIVALENCES` source root. It derives `H00`
  definitionally as `HXY 0 0` and keeps its external dependency visible through
  `ATierHXYAudit`.
* `HypothesizedObjects` contains the five explicit B-Tier native endpoint
  inhabitants used by the conditional `LANGLANDS_COMPLETION` assembly.
* `GrandRHPlusPackage` supplies one selected abstract Langlands family together
  with an explicit `GRAND_RH_PLUS` hypothesis. The aggregate audit keeps this
  additional hypothesis visible and does not assert the endpoint for every
  arbitrary family.

The open `NativeToLanglandsLift` remains an explicit argument. Successful
compilation checks these interfaces and audits; it does not create a new proof
of the external A-Tier roots, discharge the hypotheses, or prove
`LANGLANDS_COMPLETION` unconditionally.
-/
