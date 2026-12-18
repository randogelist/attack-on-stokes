# FDSN_ARITHMETICS — PRELEAN audit

Target: `FDSN_ARITHMETICS_FINITE_RELATIVE_RANK`  
Parent: `FDSP2_HYPERTRANSCENDENCE`  
Mode: static source preparation  
Toolchain inherited: Lean 4.33.0  
Native execution: not performed

## Candidate theorem

For an admissible code and every injective `k : Fin n → Jet`,

```
(n : Cardinal) ≤
  Algebra.trdeg (coefficientField ω b c.val) (Ambient ω b c.val)
```

under the domain instance for the generated germ algebra.

## Proof construction

- Install the `IsDomain` instance using `generated_domain`.
- Obtain joint germ-family independence using
  `family_independent ω hb c.property`.
- Transfer to the fraction field and relative coefficient field using
  `fraction_independent ω`.
- Restrict to the finite injective jet selection using
  `AlgebraicIndependent.comp k hk`.
- Apply `AlgebraicIndependent.cardinalMk_le_trdeg` and normalize
  `Cardinal.mk (Fin n)`.

The finite-subset variant enumerates a finite set of Jet labels and
reduces to the injective-Fin theorem.

## Static risks requiring native elaboration

1. The exact implicit arguments and universe inference for
   `fraction_independent` and `family_independent`.
2. The coercion from the `IsDomain` let-instance into the dependent
   `coefficientField` and `Ambient` expressions.
3. The cardinal simplification from `Cardinal.mk (Fin n)` to
   `(n : Cardinal)`.
4. The finite-set equivalence API and injectivity proof in the
   finite-subset corollary.
5. Lake registration and import resolution against the pinned Mathlib
   4.33 dependency.

No placeholder axiom, `sorry`, or `admit` is intentionally introduced.
The source is not compiled, so this statement is a static design claim,
not a verified absence-of-axioms audit.

## Evidence classification

PRELEAN only. No BX promotion, native worker submission, kernel
verification, conditional-formal-closure signal, or final certification.
