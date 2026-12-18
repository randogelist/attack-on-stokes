# FDSP₂ hypertranscendence

The FDSP2_HYPERTRANSCENDENCE endpoint has an R4 native work pass on leaner-e-01 (request `fdsp2-hyper-1bf004de-e01-r3`, verified source revision `c82cc4f4`, exit code 0; 3,744 compiler jobs). The theorem/source scope and the remaining final-certification boundary are recorded below.

## Project and entry point

The entry point is [main.lean](main.lean) in the namespace `NumberTheory.FrontdoorSpecialisation2.Hyper`. The [package configuration](../lakefile.toml) registers the named target `Fdsp2Hypertranscendence` in `Irrationality-operator`. Its two module patterns cover the entry point and all 21 supporting modules. The existing default targets remain unchanged.

This source uses Lean 4.33.0 and the project's native Mathlib dependency. Its existing project imports are [Frontdoor.VariableTailEdge](../Frontdoor/VariableTailEdge.lean) and [FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled](../FRONTDOOR_SPECIALISATION_2/Endpoint_uncompiled.lean). The second import provides the original definitions of `FrontdoorCode` and `PrimitiveDirichletCharacter`.

## Target

For an integer $b\ge 2$ and a single admissible `FrontdoorCode b σ`, use the project's zero-based digit indexing

$$
a_0=1,\qquad a_{j+1}=\frac{c(j)}{b^{3^{j+2}}+1},\qquad A_c(x)=\sum_{k\ge 0} a_k x^k.
$$

For the zeta case take $\omega(n)=1$. For the character case fix one primitive Dirichlet character $\omega=\chi$. Define

$$
 F_{A_c,\omega}(s,t)=\sum_{n\ge1}\omega(n)A_c(t/n^2)n^{-s}.
$$

The family is indexed by `Jet`. Each label specifies a complex shift $h$, a real $\lambda>0$, and two natural derivative orders $m,\ell$, including zero. The entry is

$$
 s\longmapsto
 \left.\partial_s^m\partial_t^\ell F_{A_c,\omega}(s+h,t)\right|_{t=\lambda}.
$$

The proposed conclusion is algebraic independence of this indexed family over the field generated over $\mathbb C$ by $s$ and $L^{(d)}(s+u,\psi)$ for every primitive $\psi$, $u\in\mathbb C$ and $d\ge0$. Functions are identified when they agree on some sufficiently far right half-plane. The derivative in $t$ is complex and is taken before evaluation at the positive real parameter.

## Public declarations in main.lean

| Declaration | Scope |
| --- | --- |
| `FDSP2_HYPERTRANSCENDENCE` | Zeta deformation over the shifted L-function field |
| `FDSP2_HYPERTRANSCENDENCE_CHARACTER` | One fixed primitive character in the deformation, with every primitive character in the base |
| `FDSP2_HYPERTRANSCENDENCE_TWIST` | One fixed multiplier of norm at most one that equals one on the identity residue class of a positive level |
| `FDSP2_HYPERTRANSCENDENCE_GERMS` | Joint independence of the zeta deformation, the coordinate and the ordinary rows over the constants |
| `FDSP2_ORDINARY_DERIVATIVES_WITH_ARGUMENT` | The coordinate and the ordinary derivatives as a subfamily |
| `onesCode` | The all-ones sequence, admissible for every base $b\ge 2$ and real parameter $\sigma$ |
| `ordinary_with_argument` | The ordinary subfamily with the code instantiated at $b=2$, $\sigma=1$, leaving no code premise |
| `FDSP2_CONTINUUM_DILATIONS` | Cardinality of the positive parameter set and independence for unshifted dilations with all argument derivatives |

The code uses `AlgebraicIndependent` on all derivative labels. It does not assert an equality of differential transcendence degrees, simultaneous variation of the twisting character, or algebraic independence of numerical odd zeta values. There is no RH premise.

## FDSN_ARITHMETICS

The canonical node `FDSN_ARITHMETICS` is the prime-indexed product-rule construction and its algebraic-independence consequence, documented in [Spine/PRIME_DERIVATION_SYSTEM.md](Spine/PRIME_DERIVATION_SYSTEM.md).

Its next opt-in intermediate consumer is [FDSN_ARITHMETICS](../FDSN_ARITHMETICS/README.md), which isolates a finite relative-transcendence-rank theorem over the FDSP2 coefficient field. That consumer is PRELEAN and is not part of the verified parent dependency closure. It identifies Dirichlet convolution with a prime-coordinate formal power-series algebra, interprets `D_p` as `∂/∂X_p`, and explains how linear independence of prime coefficient vectors forces algebraic independence. This is a source-level algebraic mechanism in the convolution algebra; it is not itself an ordinary Ax-Schanuel theorem or a universal numerical Schanuel result.

## How the proof is organized

1. [Decay](Spine/Decay.lean) and [Weight](Spine/Weight.lean) estimate the coefficients and expand the entire weight. [Mixed](Spine/Mixed.lean), [Ordinary](Spine/Ordinary.lean) and [Labels](Spine/Labels.lean) describe the analytic rows and their Dirichlet coefficients.
2. [PrimeBoundary](Spine/PrimeBoundary.lean) uses Abel limits of the von Mangoldt series on a unit residue class to separate imaginary frequencies. [Modes](Spine/Modes.lean), [ModeSeparation](Spine/ModeSeparation.lean), [Remainder](Spine/Remainder.lean) and [Collection](Spine/Collection.lean) isolate each exponent and logarithmic degree, combining coincident shifts.
3. [Dilations](Spine/Dilations.lean), [Recurrence](Spine/Recurrence.lean) and [Lags](Spine/Lags.lean) exclude a nonzero relation among the deformed rows. The identity residue class removes the fixed twist. [Characters](Spine/Characters.lean) and [OrdinarySeparation](Spine/OrdinarySeparation.lean) then use all unit classes for the ordinary terms.
4. [PrimeLeibniz](Spine/PrimeLeibniz.lean) and [PrimeCriterion](Spine/PrimeCriterion.lean) use prime-indexed derivations of Dirichlet convolution and descent on polynomial degree.
5. [Uniqueness](Spine/Uniqueness.lean) and [Realization](Spine/Realization.lean) transfer the argument to function germs and adjoin the coordinate. [Family](Spine/Family.lean) assembles the rows. [Field](Spine/Field.lean) first constructs a domain witness for the generated subalgebra and then takes its fraction field. This avoids imposing a domain assumption on the full ring of function germs.

The second static review traced the local import graph and the nine existing project modules used by the package. It checked the direct Mathlib source paths and looked for proof placeholders in the proposed source. The review made finite-sum arguments and coefficient bounds explicit. It also replaced a comparison with the zero series by Mathlib's direct eventual-zero criterion in [Realization.lean](Spine/Realization.lean). Only a future authorized Lean check can establish whether the proof terms elaborate.


## Role in the classical SCHANUEL program

This package is a structured functional-independence source that may support
the universal classical SCHANUEL research program through a separately proved
adapter. It does not itself establish the numerical Schanuel inequality for
arbitrary complex tuples.

The restricted zero-order branch-shift application is maintained separately
in [PARTIAL_SCHANUEL](../PARTIAL_SCHANUEL/README.md). That application has its
own Ax and specialization obligations and is not a prerequisite for the
universal theorem. The continuum-dilation declaration supplies a continuum
indexed family over the coefficient field; it is not a surjectivity or
arbitrary-tuple realization theorem.

The A-Tier designation is scoped to the eight parent endpoint theorems and their verified dependency closure. The R4 native work pass does not itself constitute final certification, database admission, or publication certification; the separate axiom audit and final certification remained outstanding.
