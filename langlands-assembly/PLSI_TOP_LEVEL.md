# PLSI top-level conditional closure

Branch: `langlands-angle`. Package: `langlands-assembly`.
Prepared native target: `+LanglandsAssembly.PoissonLelongTopLevel:leanArts`.
Evidence state: PREPARED_NOT_NATIVE_VERIFIED.

## Exact inherited core

`LanglandsAssembly/PoissonLelongCore.lean` is a byte-for-byte source copy of
`endpoints/poisson-lelong/PoissonLelong.lean` at
`attack-on-stokes@3b3bb4b309a7fd63e1891287f97e3710d5800578`. Its historical native E-01 work pass is
[run 47524002558](https://github.com/randogelist/test/actions/runs/47524002558/job/145686366720).
The Lean 4.33.0 and nine dependency revisions match the Langlands assembly.
The historical receipt does not verify the new module or aggregate.

The frozen PLSI identity is (∂_b + sqrt(-Δ_t)) ν = (2π)^(-1) Δ log|F|.
The weak distributional test jets, integrability, Poisson evolution,
Poincaré–Lelong, zero multiplicity, reflection, and source separation are
explicit analytic providers. PLSI itself does not imply zero source.

## Top-level skeleton

```text
existing DEDEKIND_RH
  -- positive Dedekind Cayley reduction --> GRAND_RH_PLUS
  -- Grand-to-Universal Cayley transport --> UNIVERSAL_RH_PLUS
GRAND_RH_PLUS <--> global PLSI conservation (exact normalization adapter)
UNIVERSAL_RH_PLUS <--> universal PLSI conservation (exact normalization adapter)
finite unramified Satake Ramanujan <--> local Euler-factor zero line
  <--> local PLSI conservation (exact local analytic adapter)
global AND local PLSI conservation <--> GRAND_RH_PLUS AND RAMANUJAN_GL
GRAND_RH_PLUS -- local zero displacement domination --> RAMANUJAN_GL
```

The inverse local Euler factor is exactly the finite product
`∏ j, (1 - α_j exp(-log(q) z))`, with rank positive, q>1 and all α_j nonzero.
The module derives the factor-zero and parameter-zero equivalences directly
from finite complex arithmetic, and deduces the modulus-one criterion without
postulating it. Local reflection in the PLSI provider is a separate obligation
from actual unitary automorphic data. The local finite-place result does not
assert archimedean or ramified temperedness.

The proposed sufficient global-to-local bridge is
`LocalZeroDomination`: every local Euler-factor zero has absolute real part
bounded by the displacement from 1/2 of some genuine global nontrivial zero.
This is OPEN, not a known Langlands transfer, and cannot be inferred merely
from the PLSI identity. The independent cofinal-power-displacement criterion
expresses the symmetric-power amplification strategy; actual unbounded
compatible transfers and a uniform bound are not constructed.

## Named receiving theorem

`LanglandsAssembly.PoissonLelongTopLevel.PLSI_TOP_LEVEL_CONDITIONAL_FORMAL_CLOSURE`

The proof consumes the existing generic forward-condition package,
Dedekind RH, exact global and universal PLSI adapters, finite Satake-family
data, exact local PLSI adapters, and explicit local zero domination. It
derives Universal RH Plus, Grand RH Plus, unramified finite-place Ramanujan,
and the corresponding conservation laws. No new axiom declarations or
sorry terms are introduced. Imported project modules may themselves contain
visible historical axioms. The generic capstone does not use a selected
unconditional RH axiom to close the target.

The project family types and Satake index are abstract; exact coverage of
all desired number fields, ranks, unitary cuspidal representations and
unramified places, plus genuine automorphic normalizations, is a further
provider obligation. Do not equate an arbitrary or empty index type with
the literal all-automorphic conjecture. Arbitrary shifted/residual factors
are not silently admitted as centered RH objects. Independent Hilbert–Pólya
operator construction, arithmetic positivity, and spectral exhaustion are
not supplied by this skeleton.

Native work-check success, theorem-level audit/final certification, database
admission, and binary publication remain separate. No unconditional
Grand RH or Ramanujan claim is made. The project macro goal is unchanged.
