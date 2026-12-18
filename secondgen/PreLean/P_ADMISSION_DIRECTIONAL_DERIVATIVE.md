# P-admission as the directional derivative of polynomial evaluation

**Endpoint:** `P_ADMISSION_DIRECTIONAL_DERIVATIVE`  
The [Lean proof](Spine/Admission/PDerivative.lean) covers every supported
polynomial and arbitrary complex tangent. See the [native work check](../README.md#p-functional-identities).

## 1. Finite relation data

Let (I) be finite, let
[
 Z=(Z_i)_{i\in I}\in\mathbb C^I,
]
and let (P\in\mathbb Q[X_i:i\in I]). Extend scalars to (mathbb C)
when evaluating (P).

The arithmetic evaluation map is
[
 \operatorname{ev}_Z(P)=P(Z).
]
Its kernel is the finite relation ideal
[
 \mathcal I_I=\{P:P(Z)=0\}.
]

## 2. Deformation path

For a tangent vector (h\in\mathbb C^I), define
[
 Z(\varepsilon)=Z+\varepsilon h.
]
Then the composite
[
 g(\varepsilon)=P(Z+\varepsilon h)
]
is a polynomial in the single variable (arepsilon), hence holomorphic.

The ordinary multivariate chain rule gives
[
 g'(0)
 =\sum_{i\in I}
   \frac{\partial P}{\partial X_i}(Z)h_i.
]

Thus the P-functional is exactly the directional derivative:
[
 \boxed{
 \mathfrak P_P(h)
 =\left.\frac{d}{d\varepsilon}
   P(Z+\varepsilon h)\right|_{\varepsilon=0}.
 }
]

This identity gives P-functional its intrinsic meaning. It is not an
independent positivity or rank assertion.

## 3. Relation persistence and tangent annihilation

If a relation persists along an admissible deformation,
[
 P(Z(\varepsilon))=0
]
for all sufficiently small (arepsilon), then
[
 \mathfrak P_P(h)=0
]
for its tangent direction (h=Z'(0)).

For a family of deformation parameters (c\in\mathbb C^d), if
[
 P(F(c))=0
]
on a neighborhood of (c_0), then
[
 \nabla P(F(c_0))\,DF(c_0)=0.
]

If (DF(c_0)) is surjective onto (mathbb C^I), this forces
[
 \nabla P(Z)=0.
]
A nonzero relation of minimal total degree over characteristic zero cannot
have all evaluated partial derivatives zero: any nonzero formal partial
derivative would be a lower-degree relation. Therefore a full-rank local
deformation rules out nonzero polynomial relations.

## 4. What this does and does not prove

The chain rule identity itself is unconditional and elementary.

The arithmetic application still requires:
1. the candidate relation to persist under the admissible FDSP deformation;
2. the deformation to pass through the target zeta coordinate vector;
3. the tangent map to have full rank, or at least to separate every possible
   nonzero gradient;
4. the deformation identities to be transported through the GP/HVR and
   AHVRPNT representations.

Functional hypertranscendence of the FDSP family alone does not establish
these numerical specialization and persistence conditions.

## 5. Lean interface

The existing `PFunctional.lean` defines:
- `evalP`: polynomial evaluation at the zeta-derivative family;
- `relationIdeal`: the exact kernel of evaluation;
- `gradient`: evaluation of `MvPolynomial.pderiv`;
- `SupportedOn I`: all formal partial derivatives outside finite (I)
  vanish;
- `FiniteRelation I P`: relation plus finite support;
- `PFunctional I P h`: the finite tangent pairing.

The next Lean theorem should express the derivative of the polynomial path
`ε ↦ P(Z + ε h)` and identify it with `PFunctional I P h`. The finite
support hypothesis ensures the sum is exactly over (I).
