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

## Layered source map

- `main.lean` imports the two proof layers and is the Lake root.
- `Spine/RelativeRank.lean` contains the full-family theorem and the zeta,
  fixed-character, and germ-level specializations.
- `Spine/FiniteRank.lean` contains only the finite rank corollary.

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
   `(n : Cardinal)`. The pinned Mathlib source declares
   `AlgebraicIndependent.cardinalMk_le_trdeg` with a
   `[Nontrivial R]` instance; confirm this instance is inferred for the
   coefficient `IntermediateField` over `ℂ`.
4. Lake registration and import resolution against the pinned Mathlib
   4.33 dependency, including the `FDSN_ARITHMETICS.main` root and both
   `Spine` modules.

No placeholder axiom, `sorry`, or `admit` is intentionally introduced.
The source is not compiled, so this is not a verified absence-of-axioms
audit.

## Evidence classification

PRELEAN only. No BX promotion, native worker submission, kernel
verification, conditional-formal-closure signal, or final certification.

The parent FDSP2 README records a historical R4 native pass, while the
current `FDSP2_HYPERTRANSCENDENCE/main.lean` header still says it has not
been submitted to a worker. Resolve that evidence-description discrepancy
against the exact request-bound worker receipt before treating the parent
build/cache as currently verified for this submission. The FDSN target's
own result must be bound to its exact source commit, package, target, and
explicitly assigned worker.
