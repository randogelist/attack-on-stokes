# secondgen-fdsp — isolated FDSP PreLean package

Toolchain: Lean 4.33.0
Status: source prepared; native build not run.

This package remains separate from the default secondgen core. It consumes
the existing secondgen GP source through a one-way local package dependency;
the default secondgen package does not acquire an FDSP dependency.

## Libraries

- SecondgenFdspOsculating: shared-parameter curve composition and
  iterated-derivative response interface.
- SecondgenFdspGramPencil: finite FDSP2 × GP × HVR Gram-pencil source.
  It imports the existing GPFiniteGram module and the parent FDSP2 boundary
  coefficient adapter. It defines the Mangoldt-weighted finite Gram,
  its quadratic form, symmetry, and the finite pencil matrix.

## Targets

- SecondgenFdspOsculating (existing default target)
- SecondgenFdspGramPencil (new opt-in target)

The Gram-pencil B-Tier derivation is in
PreLean/FDSP2_GP_HVR_GRAM_PENCIL_B-TIER.txt. The stronger fixed-block
prime-witness lower bounds and uniform-in-cutoff spectral confinement are
recorded in PreLean/FDSP2_GP_HVR_PRIME_WITNESS_COERCIVITY.md. Generalized
Cauchy interlacing for nested finite coordinate blocks is derived in
PreLean/FDSP2_GP_HVR_INTERLACING.md; empirical spectral convergence remains open. The exact leverage-score
trace identity and the remaining dimension-uniform tightness criterion are
recorded in PreLean/FDSP2_GP_HVR_LEVERAGE_TRACE.md. The separate
RH/QQRH–SOLOBOLO–GP–HVR moment-matching contract and conditional cyclic
intertwiner are specified in PreLean/QQRH_SOLOBOLO_GP_HVR_INTERTWINER.md.

The first source layer proves finite HVR quadratic nonnegativity and
symmetry. Eventual strict positive definiteness, the generalized positive
spectrum, and FDSP2 congruence are derived on paper but remain uncompiled.
No GP/AHVR zero-measure identification, numerical boundary independence,
P-admission, or OZDI claim is made.

## Dependencies

NativeMathlib433, IrrationalityOperator, and Secondgen are local path
dependencies. The new dependency is one-way: secondgen-fdsp imports the
secondgen arithmetic foundation, not vice versa.

No Lean/Lake build, kernel audit, or native worker verification has been run.
