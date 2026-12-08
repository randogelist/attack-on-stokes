# AX02 standalone unconditional work check

Classification: PREPARED_SOURCE_UNVERIFIED

Source preparation is confined to AX_POLYNOMIAL_EVALUATION_SUM.
The existing conditional proof and parent root source are preserved.
The new main endpoint consumes the existing AX01 theorem-backed interface
ax01_native, rather than a PowerSumCancellation hypothesis. Its exact
expanded conclusion is the vanishing evaluation sum for natDegree < q-1.

- Package: Irrationality-operator
- Module: UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_POLYNOMIAL_EVALUATION_SUM.NativeWorkCheck
- Target: +UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_POLYNOMIAL_EVALUATION_SUM.NativeWorkCheck:leanArts
- Worker: leaner-e-02
- Declaration: UniversalPrimeMonsterTheorem.ax02_native
- Expanded declaration: UniversalPrimeMonsterTheorem.polynomial_eval_sum_zero_of_natDegree_lt_native
- Hypotheses: q prime; the expanded declaration additionally takes G and its degree bound.
- Evidence required: matching native terminal exit 0 and exact transitive
  axiom readouts, without sorryAx or unapproved axioms.

The existing NATIVE_PACKAGE.+ Lake glob covers the new module. No Lake
or provider pin change. Prior parent-level work evidence remains scoped
to its original source. No final certification or binary admission claimed.
