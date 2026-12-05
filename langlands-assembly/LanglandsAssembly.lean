import LanglandsAssembly.Audit

/-!
# Langlands Assembly

Compiler-facing aggregate for the hypothesized native endpoint batch and the
conditional `LANGLANDS_COMPLETION` trilogy.

This target introduces no global instance of `StandingNativeHypotheses` and no
claim that the open `NativeToLanglandsLift` has been constructed. The imported
audit module checks the public batch and capstone interfaces at elaboration.
-/
