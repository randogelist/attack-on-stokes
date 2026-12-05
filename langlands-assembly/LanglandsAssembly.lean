import LanglandsAssembly.ATierHXYAudit
import LanglandsAssembly.Audit
import LanglandsAssembly.HypothesizedAudit

/-!
# Langlands Assembly

Compiler-facing aggregate with two deliberately separate layers:

* `ATierHXY` is a lightweight external-theorem adapter for the exact audited
  FIX6 `HXY_THREE_FUNCTION_SPACE_EQUIVALENCES` source root.  It derives
  `H00` definitionally as `HXY 0 0` and keeps its external dependency visible
  through `ATierHXYAudit`.
* `HypothesizedObjects` contains the five explicit B-Tier native endpoint
  inhabitants used by the conditional `LANGLANDS_COMPLETION` assembly.

The open `NativeToLanglandsLift` remains an explicit argument. Successful
compilation checks these interfaces and audits; it does not create a new proof
of the external A-Tier root, discharge the five hypotheses, or prove
`LANGLANDS_COMPLETION`.
-/
