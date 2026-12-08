# Conditional top-level assembly — FRONTDOOR_SPECIALISATION_2

Status: B-Tier prepared source, uncompiled. The final target is unchanged.
Every AX is a proposition (or proposition-valued structure) supplied as an
explicit theorem argument. No global AX declarations, proof placeholders,
or unproved native root have been added.

| Input | Directory | Required theorem |
| --- | --- | --- |
| AX01 | [AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE](AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE/Interface_uncompiled.lean) | Artin independence |
| AX02 | [AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION](AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION/Interface_uncompiled.lean) | Concrete Dirichlet coefficient laws and injectivity |
| AX03 | [AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT](AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT/Interface_uncompiled.lean) | Least nonzero coefficient and quantitative leading asymptotic |
| AX04 | [AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY](AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY/Interface_uncompiled.lean) | Uniform L-bound and norm summability |
| AX05 | [AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE](AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE/Interface_uncompiled.lean) | Actual weight growth and maximal digit tail |
| AX06 | [AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS](AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS/Interface_uncompiled.lean) | Quantitative separation, affine fibers, and exact endpoint fibers |
| AX07 | [AX_COUNTABLE_RELATION_EXCLUSION](AX_COUNTABLE_RELATION_EXCLUSION/Interface_uncompiled.lean) | Countable exclusion |

The top layer is [Main_uncompiled.lean](Main_uncompiled.lean).

~~~lean
theorem FRONTDOOR_SPECIALISATION_2_MAIN
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (AX01 : AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE)
    (AX02 : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION)
    (AX03 : AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT)
    (AX04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (AX05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (AX06 : AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K)
    (AX07 : AX_COUNTABLE_RELATION_EXCLUSION K) :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K
~~~

Dependency order: AX01 consumes the concrete laws from AX02 to produce
linear independence of the actual coefficient functions. AX03 consumes
that result and the zero-coefficient identity. AX06 consumes AX03's output,
AX04 and AX05; AX07 consumes AX06's exact finite-fiber output. AX04 also
supplies the summability conjunct of the existing target. Every one of the
seven arguments is used, rather than merely listed beside an assumed root.

AX07 has a receiver theorem proved from the existing prepared countability
bridge. The six-input root uses this receiver. All interfaces remain
uncompiled, including the receiver, so neither variant is a native pass.

The final intended native root will retain only the ordinary field and
countability binders. It must supply each mathematical theorem from its
own folder. The geometric Hausdorff corollary remains separate, as in
THEOREM_PACKAGE.md. No claim is made about independence of the undeformed
L-values or joint algebraic independence.

The original Endpoint_uncompiled.lean and certified FRONTDOOR source are
preserved. FRONTDOOR_SPECIALISATION_1 is a separate target and is unchanged.
The new AX04 explicitly separates norm summability from complex summability.

Native candidate module: FRONTDOOR_SPECIALISATION_2.Main_uncompiled.
Library: FrontdoorSpecialisation2 (unchanged default targets).
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean v4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
No Lean, Lake, kernel audit, explicit hashing, worker assignment, CI
submission, state polling, final certification, or project goal change.
