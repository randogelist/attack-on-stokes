# AX01 — B-Tier indexed native-package map

**Endpoint:** `NumberTheory.FrontdoorSpecialisation2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE`  
**Parent:** FDSP2; scope AX01 only.  
**Classification:** source index and B-Tier mathematical derivation.  
**Inspected baseline:** `545e8e06a44d3fe132795134e0cc4bb1e5ae1ee0`. The AX01, AX02 and capstone source was also read at `ec0ed4c4fe1392b9eb932d924bf4bff7f2cffbcf`.  
**Foundation:** Lean 4.33.0; Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`; retained provider pin `286f544daf68c3dbb0aba5f3493f105d92157d78`.

## 1. Exact local contract

Public entry: [SUB_PACKAGE_MAIN.lean](SUB_PACKAGE_MAIN.lean).
Existing [main endpoint](main-endpoints/Endpoint_uncompiled.lean):

```lean
theorem AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE
    (M I F : Type*) [MulOneClass M] [CommRing F] [IsDomain F]
    (f : I → M →* F) (hf : Function.Injective f) :
    LinearIndependent F (fun i => (f i : M → F))
```

This generic Dedekind root has no external research premise. Injectivity is a necessary theorem binder. For FDSP2 the concrete receiver is `LinearIndependent ℂ dirichletCoefficient`; its injectivity and multiplicative laws are supplied by AX02, not proved by the generic AX01 theorem.

## 2. Indexed native sources

| ID | Exact existing declaration / source | AX01 role | Classification |
|---|---|---|---|
| N01 | [linearIndependent_monoidHom](https://github.com/randogelist/attack-on-stokes/blob/545e8e06a44d3fe132795134e0cc4bb1e5ae1ee0/LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/LinearAlgebra/LinearIndependent/Basic.lean#L498) | Independence of all monoid homomorphisms into a domain | Pinned vendored Mathlib proof |
| N02 | [LinearIndependent.comp](https://github.com/randogelist/attack-on-stokes/blob/545e8e06a44d3fe132795134e0cc4bb1e5ae1ee0/LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/LinearAlgebra/LinearIndependent/Defs.lean#L203) | Injective reindexing | Pinned vendored Mathlib proof |
| N03 | [dirichletCoefficient](https://github.com/randogelist/attack-on-stokes/blob/545e8e06a44d3fe132795134e0cc4bb1e5ae1ee0/Irrationality-operator/FRONTDOOR_SPECIALISATION_2/AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION/main-endpoints/Endpoint_uncompiled.lean) | Actual function f_i(n)=χ_i(n)/n^(2k_i+1) | Project definition |
| N04 | [dirichletCoefficientHom](https://github.com/randogelist/attack-on-stokes/blob/545e8e06a44d3fe132795134e0cc4bb1e5ae1ee0/Irrationality-operator/FRONTDOOR_SPECIALISATION_2/AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE/main-endpoints/Endpoint_uncompiled.lean) | Bundle as monoid hom using AX02.one and AX02.mul | Prepared project definition |
| N05 | [dirichletCoefficientHom_injective](https://github.com/randogelist/attack-on-stokes/blob/545e8e06a44d3fe132795134e0cc4bb1e5ae1ee0/Irrationality-operator/FRONTDOOR_SPECIALISATION_2/AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE/main-endpoints/Endpoint_uncompiled.lean) | Transfer AX02.injective through evaluation | Prepared project proof |
| N06 | [linearIndependent_iff](https://github.com/randogelist/attack-on-stokes/blob/545e8e06a44d3fe132795134e0cc4bb1e5ae1ee0/LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/LinearAlgebra/LinearIndependent/Defs.lean#L726) | Nonzero finitely supported combinations cannot be zero | Pinned vendored Mathlib proof |
| N07 | [Finsupp.linearCombination_apply](https://github.com/randogelist/attack-on-stokes/blob/545e8e06a44d3fe132795134e0cc4bb1e5ae1ee0/LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean#L59) | Identify linear combination with coefficient sum | Pinned vendored Mathlib proof |
| N08 | [relationCoefficient](https://github.com/randogelist/attack-on-stokes/blob/545e8e06a44d3fe132795134e0cc4bb1e5ae1ee0/Irrationality-operator/FRONTDOOR_SPECIALISATION_2/AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT/main-endpoints/Endpoint_uncompiled.lean) | Exact downstream coefficient expression | Project definition; AX03, not an AX01 import |

N01–N02 close the generic endpoint. N03–N05 supply the concrete adapter. N06–N08 identify the downstream readout. AX01 must not import AX03: formulate finite-relation nonvanishing directly with `g.sum`, and let AX03 identify it with its own `relationCoefficient`. The selected `NativeMathlib433` library uses `MMSMFoundation` as its source directory; the 4.34rc2 copy is not the selected foundation.

## 3. Indexed B-Tier derivation

### B01.1 — Dedekind multiplicative independence

Suppose a nonzero finite relation among distinct unital multiplicative functions has minimal support S. A singleton support is impossible by evaluation at 1. Choose distinct f_a and f_b in S and x with f_a(x)≠f_b(x). For every y, subtract f_a(x) times the relation at y from the relation at xy:

    sum_(i in S) g_i (f_i(x)-f_a(x)) f_i(y) = 0.

The a-coordinate vanishes and the b-coordinate remains nonzero because the codomain has no zero divisors. This contradicts minimal support. N01 contains the existing formal proof (using finite induction). No character orthogonality, prime distribution, RH, or analytic convergence is required.

### B01.2 — Injective reindexing

Restrict all homomorphisms along an injective family f:I→(M→*F). Apply N02 to N01. The existing generic AX01 proof is:

```lean
exact (_root_.linearIndependent_monoidHom M F).comp f hf
```

### B01.3 — Concrete coefficient homomorphism

For h:AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION, use N03 and N04 to define `dirichletCoefficientHom h i : ℕ →* ℂ`, with h.one i and h.mul i as the law proofs. Retain the actual primitive character and odd-weight index and the original value at n=0. This consumes AX02; it does not discharge AX02.

### B01.4 — Concrete independence

N05 transfers equality of homomorphisms to equality of coefficient functions by evaluation at every natural number. AX02.injective yields equality of indices. Apply B01.2:

    AX02 => LinearIndependent ℂ dirichletCoefficient.

The current capstone already performs this argument inline. It may be moved to an AX01 local main endpoint without changing the theorem or AX02 hypotheses.

### B01.5 — Positive-index finite-relation nonvanishing

For nonzero g:DirichletLIndex→₀ℂ, put a_g(n)=g.sum (fun i z => z * dirichletCoefficient i n). If all a_g(n)=0, function extensionality, N07 and N06 imply g=0, contradiction. Thus some n has a_g(n)≠0. At n=0 every coefficient vanishes by AX02.zero, hence n≥1.

    AX02 => ∀ g ≠ 0, ∃ n : ℕ, 1 ≤ n ∧ a_g(n) ≠ 0.

AX03 may select the least such n and prove the first surviving coefficient estimate. That analytic step is not an AX01 obligation.

## 4. Planned local assembly

| Supplication | Local responsibility | Native reuse | Residual input |
|---|---|---|---|
| supplication_01 | Dedekind root and injective reindexing | N01–N02 | Ordinary theorem binders only |
| supplication_02 | Actual coefficient homomorphism and injectivity adapters | N03–N05 | AX02.one, AX02.mul, AX02.injective |
| supplication_03 | Finite-relation nonvanishing and positive-index witness | N06–N07 | Concrete independence and AX02.zero |
| main-endpoints | Generic AX01, concrete independence and positive-index witness | All local supplications | AX02 only for concrete readouts |
| SUB_PACKAGE_MAIN | Public local main-endpoint imports | main-endpoints | No extra input |

This is a planned partition, not a claim that the supplication files have already been created. Preserve the existing declaration names and compatibility facade. The top-level FDSP2 capstone should consume the concrete independence readout through SUB_PACKAGE_MAIN. No direct global imports of supplications. AX03 is downstream, not a local prerequisite.

## 5. Evidence and exclusions

- Generic AX01 has a complete B-Tier proof using the exact proof-bearing vendored theorem. The concrete coefficient independence implication is conditional on AX02.
- The scoped project search found the vendored Dedekind theorem and existing FDSP2 wrapper. No independent certified AX01 theorem-binary is established by this index.
- Positive-integer nonvanishing suffices; no prime-supported nonvanishing, independence of undeformed L-values, algebraic independence, or irrationality of individual L-values is claimed.
- Source index only. No Lean source change, local Lean/Lake/kernel audit, explicit hashing, worker assignment, compilation, CI polling, provider-pin change, project-goal change, or evidence promotion.

**Assessment:** AX01 generic B-Tier mathematical closure; concrete FDSP2 independence is a closed implication from AX02. Native work verification of the relocated AX01 source remains outstanding.
