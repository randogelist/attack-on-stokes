import LanglandsAssembly.SoftATierClosureContractAudit
import LanglandsAssembly.SoftATierGrandRHClosureAudit
import LanglandsAssembly.SoftATierGrandRHInvestigationAudit
import LanglandsAssembly.SoftATierUniversalClosureAudit

/-!
# Legacy selected Soft-A aggregate

Historical selected Soft-A wrappers and their audit surfaces remain available
through this explicit import for provenance and bridge research.  They are no
longer transitively imported by the default `LanglandsAssembly` aggregate.

New theorem code should prefer:

```lean
import LanglandsAssembly.NativeImports
```

and supply all nonstandard bridge packages and RH-level proofs explicitly.
-/
