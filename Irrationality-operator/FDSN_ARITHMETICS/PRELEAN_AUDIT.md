# FDSN_ARITHMETICS — PRELEAN audit

Primary target: `FDSN_ARITHMETICS`  
Derived target: `FDSN_ARITHMETICS_FINITE_RELATIVE_RANK`  
Parent: `FDSP2_HYPERTRANSCENDENCE`  
Mode: static source preparation  
Toolchain inherited: Lean 4.33.0  
Native execution: not performed

## Primary theorem family

The principal theorem `FDSN_ARITHMETICS` gives full relative algebraic
independence for every admissible FDSP2 code and twist. The public source
also includes the zeta specialization, fixed-character specialization,
and germ-level endpoint. All are wrappers around the corresponding
already-defined parent results; they do not introduce new mathematical
assumptions.

For every admissible FDSP2 code and twist, under the domain instance for
the generated germ algebra:

```
AlgebraicIndependent
  (coefficientField ω b c.val)
  (jetInField ω b c.val)
```

This is the full indexed jet family, not only a finite subfamily.

## Proof construction

- Install the `IsDomain` instance using `generated_domain`.
- Obtain joint germ-family independence using
  `family_independent ω hb c.property`.
- Transfer to the fraction field and relative coefficient field using
  `fraction_independent ω`.
- Expose the resulting full-family statement as `FDSN_ARITHMETICS`.

The finite relative-rank corollary:

- Restricts the full independent family along an injective
  `k : Fin n → Jet`.
- Applies `AlgebraicIndependent.cardinalMk_le_trdeg`.
- Normalizes `Cardinal.mk (Fin n)` to `(n : Cardinal)`.

## Static risks requiring native elaboration

1. The exact implicit arguments and universe inference for
   `fraction_independent` and `family_independent`.
2. The coercion from the `IsDomain` let-instance into the dependent
   `coefficientField` and `Ambient` expressions.
3. The cardinal simplification from `Cardinal.mk (Fin n)` to
   `(n : Cardinal)`.
4. Lake registration and import resolution against the pinned Mathlib
   4.33 dependency.

No placeholder axiom, `sorry`, or `admit` is intentionally introduced.
The source is not compiled, so this is not a verified absence-of-axioms
audit.

## Evidence classification

PRELEAN only. No BX promotion, native worker submission, kernel
verification, conditional-formal-closure signal, or final certification.
