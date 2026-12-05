# First native input-layer check — Lean 4.33.0

Source baseline: a79a12879447c83d080d8ff2d56e061290fae434. This change isolates the hypothesized endpoints
of the quarter-scale eventual Goldbach spine. It is not a proof of any of
the admitted statements.

## Foundation

- Existing Lean toolchain: leanprover/lean4:v4.33.0 (unchanged).
- Existing Mathlib revision: db584cd6d46c92f209a44c0f1c829460d327499d.
- Existing lock: nine pinned Git dependencies plus the sibling
  LanglandsAssembly source dependency. No version or provider-pin change.

## Root declarations

GoldbachConjecture/HypothesizedEndpoints.lean relocates the two original
declarations, with exactly the same qualified names and types:

    GoldbachConjecture.EventualGoldbachAxioms.binaryFourierSplit
      : QuarterScaleArithmetic.BinaryFourierSplit

    GoldbachConjecture.EventualGoldbachAxioms.quarterScaleMajorArc_of_primitiveGRH
      : LanglandsAssembly.PoissonLelong.PrimitiveDirichletGRH
          -> QuarterScaleArithmetic.QuarterScaleMajorArcEstimate

The module checks the actual Universal RH, literal Dirichlet coverage,
primitive GRH, quarter-scale estimate, quarter-scale minor-arc margin,
and eventual strong Goldbach proposition signatures. No inhabitant of
Universal RH, coverage, or the minor-arc margin is declared. Optional
AHVRPNT/HXY/HVR/Cayley reuse remains separate in ExistingEndpoints.lean
and is not part of this minimal quarter-scale receiving chain.

The old receiving module imports this root and keeps both capstones.
The separate Fourier-elimination candidate is preserved unchanged.
The endpoint check still imports the concrete arithmetic and its
necessary Langlands/Mathlib dependencies; it excludes the downstream
epsilon-dominance and Fourier-elimination proof modules.

## Intended verification order

1. +GoldbachConjecture.HypothesizedEndpoints:leanArts
2. +GoldbachConjecture.EventualGoldbachAudit:leanArts
3. +GoldbachConjecture.EventualGoldbachOneAxiomAudit:leanArts

This is a work sequence, not a scheduler dependency or an automatic
dispatch. Obtain exact matching native work evidence for stage 1
before submitting a new downstream stage. The previous request
eventual-goldbach-quarter-08267f26-e02-r1 remains immutable, with its own
source binding; this change cannot retroactively replace it.

No assistant-local Lean or Lake execution, no kernel audit, no explicit
hash operation, no CI polling. No evidence promotion. A successful root
compilation would establish only well-typed hypotheses and declarations,
not the truth of the two axioms, a Goldbach proof, or final certification.
