# Conditional top-level assembly — FRONTDOOR_SPECIALISATION_2

Status: [COMPILABLE THEOREM](COMPILABLE_THEOREM.txt) — all seven B-Tier indexes complete; conditional Lean assembly present. Formal implementation of AX02–AX06 remains outstanding. Native verification and final certification are not requirements of this classification. The final target is unchanged.
The root theorem takes five mathematical AX inputs. AX01 is a proved Mathlib bridge. The countable-exclusion
step is a proved generic bridge, not a seventh research hypothesis.

| Input | Directory | Required theorem |
| --- | --- | --- |
| AX01 | [AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE](AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE/Interface_uncompiled.lean) | Proved from Mathlib Dedekind independence; not a root hypothesis |
| AX02 | [AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION](AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION/Interface_uncompiled.lean) | Concrete coefficient laws and injectivity |
| AX03 | [AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT](AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT/Interface_uncompiled.lean) | First nonzero coefficient and quantitative shift asymptotic |
| AX04 | [AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY](AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY/Interface_uncompiled.lean) | Uniform L-bound and absolute outer summability |
| AX05 | [AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE](AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE/Interface_uncompiled.lean) | Actual weight growth and maximal digit-tail bound |
| AX06 | [AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS](AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS/Interface_uncompiled.lean) | Finite fibers for every nontrivial Option-indexed relation, including the constant coordinate |

The top layer is [Main_uncompiled.lean](Main_uncompiled.lean). Its named public soft endpoint is `FRONTDOOR_SPECIALISATION_2_CONDITIONAL_CLOSURE`; `FRONTDOOR_SPECIALISATION_2_MAIN` is the underlying assembly theorem.

~~~lean
theorem FRONTDOOR_SPECIALISATION_2_MAIN
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (AX02 : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION)
    (AX03 : AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT)
    (AX04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (AX05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (AX06 : AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K) :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K
~~~

Dependency order:

1. AX02 packages the concrete coefficient functions as monoid homomorphisms and supplies their injectivity.
2. AX01 applies Mathlib's `linearIndependent_monoidHom` theorem to obtain linear independence of the coefficient functions.
3. AX03 converts that independence and the zero coefficient at `n = 0` into the quantitative first-nonzero-coefficient estimate.
4. AX04 supplies the absolute convergence conjunct of the target and the uniform L-series bounds.
5. AX05 supplies the actual FRONTDOOR superlacunary domination and maximal tail estimate.
6. AX06 consumes AX03–AX05 and proves the exact `DirichletFiniteRelationFibers` proposition used by the endpoint.

The `AX_COUNTABLE_RELATION_EXCLUSION` folder contains the generic theorem
`AX_COUNTABLE_RELATION_EXCLUSION_of_endpoint`. It is proved from finite
relation fibers by countability of the index and coefficient types, followed
by a countable union of finite sets. `Main_uncompiled.lean` invokes this
theorem directly; it is not an extra AX parameter.

The AX06 obligation is deliberately stated as the exact endpoint-fiber
conclusion. Its mathematical proof should establish finite affine fibers for
nonconstant combinations using first-differing-digit domination, then
handle the constant-only relation separately. No circular `endpoint_finite`
field is included in an AX package.

The final intended native root will retain only the ordinary field and
countability binders once AX02–AX06 are supplied as actual theorems. AX01 is
already proved from the pinned Mathlib theorem. The conditional closure is a
kernel theorem with explicit AX parameters; it introduces no global axioms. The
geometric Hausdorff corollary remains separate. No claim is made about
independence of the undeformed L-values or joint algebraic independence.

The original Endpoint_uncompiled.lean and certified FRONTDOOR source are
preserved. FRONTDOOR_SPECIALISATION_1 is a separate target and is unchanged.
The Lake default target is unchanged.

Native candidate module: FRONTDOOR_SPECIALISATION_2.Main_uncompiled.
Library: FrontdoorSpecialisation2.
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean v4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
No Lean, Lake, kernel audit, explicit hashing, worker assignment, CI
submission, state polling, final certification, or project goal change.

## Public subpackage boundary

`Main_uncompiled.lean` imports the seven `AX_*/SUB_PACKAGE_MAIN.lean` entry points. Each imports `main-endpoints/Endpoint_uncompiled.lean` within that AX directory. The old `Interface_uncompiled.lean` files are compatibility imports. Local proof supplications are to be consumed through the local main endpoint, never directly by the capstone. The five-input conditional theorem and its proof body are unchanged. This source reorganization has not been natively compiled.
