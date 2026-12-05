import LanglandsAssembly.Audit
import LanglandsAssembly.HypothesizedAudit

/-!
# Langlands Assembly

Compiler-facing aggregate for the five explicit hypothesized native endpoint
objects and the conditional `LANGLANDS_COMPLETION` trilogy.

The five endpoint inhabitants are axioms in
`LanglandsAssembly.HypothesizedObjects`; the aggregate deliberately exposes
them so a native work check tests the intended downstream API.  The open
`NativeToLanglandsLift` remains an explicit argument, and successful
compilation does not promote any hypothesis to a proved theorem.
-/
