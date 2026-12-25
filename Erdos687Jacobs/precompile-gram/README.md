# Erdős 687 — generic finite Gram diagonalization precompile

Source: `GramDiagonal.lean`, extracted and generalized from the
project-native `FrontierPrime.Spine.Diagonal` operator.

Declarations:
- `Erdos687Gram.form`
- `Erdos687Gram.Diagonal`
- `Erdos687Gram.Diagonal.mass_pos`
- `Erdos687Gram.Diagonal.expand`
- `Erdos687Gram.Diagonal.form_eq`

The module isolates the finite weighted Gram factorization and normalized
transform identity from the FrontierPrime-specific Plan/density carriers.
This is the generic algebraic shape needed for the D94 local-density
quadratic form. It does not prove that the Erdős residue-incidence kernel
satisfies the Gram hypotheses or establish the D12 survivor-conditioned
moment estimates.

Toolchain: Lean 4.33.0.
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.
Library/target: `GramDiagonal` / `+GramDiagonal:leanArts`.

No local Lean/Lake/kernel execution was performed. Native worker compilation
is required before treating the operator as compiled.
