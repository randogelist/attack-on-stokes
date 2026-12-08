# Conditional formal closure

**Scope:** T3 conditional implication only; no inhabitant of a research input is asserted.

The direct top layer is [ConditionalMain_uncompiled.lean](ConditionalMain_uncompiled.lean).
Its input is `ConditionalWXInputs`: one fixed prime family and WX01--WX08, with WX04 depending on the exact WX01--WX03 objects and WX05--WX06 on that very same limiting measure family. WX07 and WX08 are the polynomial specialization and critical-Hausdorff transfer interfaces.

The principal declaration is:

~~~lean
theorem FRONTDOOR_T3_CONDITIONAL_OF_ALL_WX
    (W : ConditionalWXInputs) :
    ConditionalT3Target W.primes W.WX04.measure
~~~

The statement duplicates the exact original T3 target definition under a distinct name so that the seven-input receiver and the direct receiver can coexist without declaration conflicts. It proves scalar nullity, countable exceptional-set assembly, full-measure real good set, and denominator-cleared functional algebraic independence. No premise states T3 itself. Every large research assumption is kept in its existing endpoint folder. No global axiom, sorry or admit is introduced.

| Folder | Conditional input |
|---|---|
| WX_PADIC_RESIDUE_MAP | Exact typed residue matrix and valuations |
| WX_KREIN_PADIC_INTERSECTION | Basis, rank and coefficient height |
| WX_FIXED_PRIME_SCALING | Cofinal positive-dimensional truncations |
| WX_PRIME_LOCAL_SPECTRAL_LIMIT | Positive relative-pencil readout, rescaling, limits, and analytic admissibility |
| WX_PRIME_COVARIANCE_MOMENT_RANK | Fixed late block covariance rank |
| WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE | Quantitative finite-grid probability bound |
| WX_FUNCTION_SPECIALISATION | Nonzero rational polynomial specialization |
| WX_FRONTDOOR_HAUSDORFF_TRANSFER | Product-null to critical Hausdorff-null transfer |

WX09 remains an optional external AX-family identification and is not required for T3. The original seven-input main theorem is preserved as a separate receiver using the WX03 rank-to-scaling derivation. That derivation is now declared as a data-producing definition, not as a proposition-valued theorem.

**Build route:** existing Irrationality-operator package, pinned Lean 4.33.0 and native dependency manifest. The direct receiving module is the named target `+FRONTDOOR_SPECIALISATION_1.ConditionalMain_uncompiled:leanArts`. Its import closure excludes the derived WX03 proof and unrelated WX05 auxiliary research. All sources remain uncompiled until matching native evidence is observed. No unconditional T3, satisfiability of the WX packet, or final certification is claimed.
