# ODD-ZETA CONDITIONAL IRRATIONALITY SKELETON

Branch: work/odd-zeta-irrationality-conditional-skeleton
Base: randogelist/attack-on-stokes@82a89bce9f3128ae1be84be1043c6672181a6eb6
Package: attack-on-zeta-odd
Classification: B-Tier conditional formula / source prepared
Lean: leanprover/lean4:v4.33.0
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d
Provider observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78
Provider pin adoption: NONE
Execution: NO worker assigned; NO Lean/Lake/kernel execution. All new Lean files are _uncompiled.

## Files

- OddZetaSOLOBOLOAX_uncompiled.lean
  One proposition-valued named AX input for the full odd-zeta scalar-product
  moment representation.
- PearsonWindowArithmetic_uncompiled.lean
  Actual rational affine matrix-pencil data, selected submatrix determinant,
  positive clearing factor, rank/nonvanishing condition, integer-normalization
  condition, and analytic smallness condition. The nonzero-integer lower
  bound is derived, not postulated.
- OddZetaIrrationalitySpine_uncompiled.lean
  Finite-window, cofinal, and combined conditional formula theorems.
- ODD_ZETA_CONDITIONAL_IRRATIONALITY_SKELETON_uncompiled.md
  This specification.

## Conditional formula

For each finite window vector z, a provider contains:
1. a rational affine matrix pencil A_n(X);
2. a selected square minor Delta_n(X);
3. admissible indices;
4. a positive integer clearing factor D_n;
5. nonvanishing of Delta_n at the actual zeta vector;
6. under joint rationality, D_n*Delta_n(z) is an integer;
7. at one admissible index, |D_n*Delta_n(z)|<1.

Then joint rationality forces a nonzero integer of absolute value below one,
a contradiction. Hence at least one coordinate of every certified window is
irrational.

For every starting index N, choose a positive finite length K_N and provide
the Pearson certificate on
z=(zeta(2N+3), zeta(2N+5), ..., zeta(2(N+K_N-1)+3)).
The lengths may grow with N; no bounded-gap conclusion is assumed. The
cofinal theorem then yields an irrational odd-zeta value beyond every N.

## Single named AX

AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE is one explicit proposition-valued input,
passed as a theorem argument. It covers each odd weight 2k+3 and gives:
- a symmetric scalar product;
- a self-adjoint contractive shift;
- an exact Pearson/Hurwitz moment Gram readout;
- finite Gram-form nonnegativity and the SOLOBOLO two-channel defect identity.

The AX does NOT assert irrationality, nonzero arithmetic minors, integrality
under rational specialization, or analytic determinant decay.

## Status boundaries

The three Pearson provider fields are still uninstantiated from the published
rational-function construction. Thus the top theorem is a genuine conditional
formula/skeleton, not an unconditional irrationality proof.

The repository Lake default target remains ZetaOddConditional. Two new opt-in
Lean targets are registered and remain excluded from defaultTargets.
The provider revision was observed read-only; the existing consumer pin was
not changed. No compile, native work pass, final certification, database
admission, or publication evidence is claimed.
