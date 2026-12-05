# Soft A-Tier closure

Branch: `langlands-angle`

Package: `langlands-assembly`

Target: `LanglandsAssembly`

## Classification

This package has **Soft A-Tier closure** in the project sense:

- the A-Tierable endpoint types and identity packages are explicit and remain
  visible in theorem-level axiom audits;
- unresolved mathematical transfers are isolated in named condition objects;
- the target RH-level propositions are derived by kernel terms from those
  conditions and an explicit premise;
- no theorem in this layer is advertised as an unconditional proof of RH,
  Dedekind RH, GrandRH-plus, Universal-RH-plus, or Dirichlet GRH;
- a native work pass checks the exact formal architecture only and is not final
  certification, database admission, or unconditional evidence promotion.

## Minimal GrandRH-plus root

The selected root is

```lean
POTENTIALLY_A_TIERABLE_SOFT_A_CLOSURE :
  DEDEKIND_RH selectedDedekindFamily →
    GRAND_RH_PLUS selectedLanglandsFamily
```

The selected condition package contains only:

```text
one Dedekind family
one Langlands family
one positive Dedekind Cayley reduction
```

It contains neither a proof of `DEDEKIND_RH` nor an inhabitant of
`GRAND_RH_PLUS`.

`SoftATierGrandRHClosure.SOFT_A_TIER_FORMAL_PROPERTY_CLOSURE` exports, under the
same explicit premise:

```text
GRAND_RH_PLUS
FamilyAllSlopeQQRH
FamilyCofinalSlopeQQRH
FamilyCayleyZeroLoss
FamilyCayleySaturation
FamilyCayleyUnitEnergyPreservation
```

## Route-level investigation atlas

`SoftATierGrandRHInvestigation.ForwardRoute` makes four constructive routes
interchangeable through `DedekindCayleyTransport`:

1. `PositiveDedekindCayleyReduction`;
2. `DedekindRealPartZeroCover`;
3. `DedekindExactZeroCover`;
4. `FinitePositiveDedekindCayleyDecomposition`.

For any route, the theorem

```lean
DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_ROUTE
```

derives the target.  The proof-carrying object

```lean
InvestigationCertificate A K F
```

records the explicit source premise, its Cayley-normal form, the exact transport,
and the complete six-property target bundle.  It can be constructed only after
a `DEDEKIND_RH K` argument is supplied.

## Optional extensions

The minimal closure deliberately excludes three stronger inputs:

- `EquivalenceExtension`: a zero-preserving Dedekind subfamily embedding,
  upgrading the forward route to the complete Dedekind--GrandRH equivalence
  chain;
- `RiemannExtension`: a same-family `GRAND_RH_PLUS → RiemannHypothesis`
  specialization, exporting H_XY, H00, Banach/Hilbert/holomorphic extension,
  native QQRH, and Riemann-Cayley consequences;
- `DirichletLiftExtension`: an explicit inhabitant of the copied
  cross-character frontier, exporting primitive/textbook Dirichlet GRH, finite
  Dirichlet factorization, and the generalized Cayley/completed-pair atlas.

These are ordinary explicit arguments.  They are not dependencies of the
selected minimal Soft A-Tier certificate.

## Universal closure contract

`SoftATierClosureContract` freezes the research-facing closure object.  Its
selected theorem

```lean
SOFT_A_TIER_CLOSURE : SelectedClosureStatement
```

retains selected-family Dedekind RH as a premise and exports the Universal and
Grand formal property bundles.  Named projections expose Universal-RH-plus,
Universal Cayley zero loss, GrandRH-plus, family QQRH, Cayley zero loss,
saturation, and unit-energy preservation.

The replacement equivalence atlas uses separately visible reverse conditions
and asserts equivalence structure only.  It does not assert the truth of an RH
node.

## Promotion boundary

Promotion beyond Soft A-Tier requires replacing the visible A-Tierable adapters
and bridge axioms by exact imported or reconstructed proof terms at pinned
source revisions, followed by their own native work checks and theorem-level
axiom audits.  No successful build of this package alone performs that
promotion.
