# CX_LIOUVILLE · T³ · PreLean r2 (PreFix)

This package adds `Ramanujanse/Ramanujanse/T3Liouville` at the repository root.
It targets `randogelist/attack-on-stokes` main at
`b32eb0b0842938b1cab11c1ec51cb0b43af16191` and the existing Ramanujanse
package on Lean 4.33.0. No package manifests, pinned dependencies, existing
modules or worker configuration are changed.

The entry point is `Ramanujanse.T3Liouville.main`. The optional
`Ramanujanse.T3Liouville.WorkCheck` imports it and checks public signatures.
These are prepared sources. They have not been submitted to a worker or
verified by Lean. No regularity result or operator bound is certified.

## PreFix r2

For the analytical statement alone, import
`Ramanujanse.T3Liouville.Spine.Statement`. Its two direct imports are
`Ramanujanse.T3Liouville.Spine.Operator` and `SingularClosure.GalerkinAlgebra`.
It defines the phase and the operator, and includes `CX_LIOUVILLE_IFF_UNIT`
and `LIOUVILLE_COUNTERTEST`. The cofinal version still uses the native
fixed-cutoff bound and is available through `main`.

This revision keeps the 67 theorem statements and 35 other declarations
from r1. The source comparison covered declaration text, namespaces and
section variables. Lean elaboration remains pending. In particular, r2
makes the rescaling rewrite, the synthesis indices, the order bounds and
the action supremum argument explicit. Initial nonnegativity follows
directly from the first cutoff and the same Bessel bound used at every n.

## Statement

`T3Liouville.CX_LIOUVILLE ν` is the weighted inequality for the native
spherical coefficient operator. Positive viscosity is explicit on the
theorems. Logical n starts at 0 and denotes physical cutoff N = n+1.

For every R > 0 there must be a C ≥ 0 working for all n, all real polynomial
tests p with terms of degree ≥ 4, and all B ≥ 0. If

    |L p(y)| ≤ B Z(y)² / ν³       whenever E(y) ≤ R²,

then

    |p(x)| ≤ C B                  whenever Z(x) ≤ R².

Both quantifiers over states are restricted to the real, divergence-free,
mean-zero Fourier arrays on the ball of radius N. E is the squared L² norm
and Z is the squared gradient norm with the unit-period factor 2π. The
condition at zero is automatic because the coefficient field vanishes there.
Quantifying over all majorants B directly expresses the weighted norm
inequality, including the zero case. No flow is used in this definition.

The expression language has scalar, coordinate, addition and multiplication
constructors. The structural order is a lower bound on monomial degree.
Deleting terms of degree below four after expansion represents every allowed
test whose jets through degree three vanish on the linear phase space.
Real and imaginary parts of the coefficient coordinates span its real dual.
Off-cutoff coordinates and their velocities vanish. The operator uses the
actual projected convolution in `SingularClosure.galerkinRhs`.

## Main declarations and inputs

| Declaration | Inputs beyond positive viscosity and ordinary parameters |
| --- | --- |
| `CX_LIOUVILLE_IFF_UNIT` | None. Rescaling includes B = 0. |
| `FIXED_CUTOFF_LIOUVILLE` | None. The constant may grow with N. |
| `evaluationNorm_le_total` | Membership in the energy ball. |
| `EVALUATION_NORM_EQ_TOTAL_ACTION` | Energy-ball membership and `WindowApprox`. |
| `CX_LIOUVILLE_IFF_UNIFORM_ACTION` | `WindowApprox`. |
| `NSE_B_OF_UNIFORM_ACTION` | The uniform action estimate. Applies the imported XRegular QFB theorem. |
| `NSE_B_OF_CX_LIOUVILLE` | `WindowApprox` and the proposed CX. |
| `CX_LIOUVILLE_OF_NSE_B` | Compact restarts, the joint limit under NSE_B, and NSE_B. |
| `CX_LIOUVILLE_IFF_NSE_B` | `WindowApprox`, compact restarts, and the joint limit under NSE_B. |
| `SCB_NOT_CX_LIOUVILLE` | `WindowApprox` and the native stopped commutator bound. |
| `LIOUVILLE_COFINAL_COUNTERTEST` | Failure of CX. One radius gives unbounded normalized evaluations beyond each cutoff. |

## Analytical work still needed for a fully native equivalence

1. **WindowApprox.** At a fixed n, radius and finite time T, approximate the
   action up to T in value and its directional derivative with error at most
   ε times the initial rate. The desired derivative equals the terminal rate
   minus the initial rate by time translation. The on-paper proof uses smooth
   dependence of the finite ODE, approximation in C⁴ on a cube and subtraction
   of the lower Taylor terms. No uniformity in cutoff or time is required.
2. **CompactRestart.** Realize H with the strong H¹ topology, a compact set K
   obtained by smoothing at a short positive time, the projection from K to
   smooth data, and the exact payment split. The short-time enstrophy estimate
   controls the initial payment and gives a state bounded in H².
3. **CompactRestart.Joint under NSE_B.** Attach R07's joint Galerkin limit
   for varying projected states on K, using smoothing and gluing to pass from
   smooth global regularity to H¹. The compact-cover argument in the source
   converts this local information to a uniform bound. Pointwise convergence
   at fixed data alone would not justify that step.

The inequality itself is the open CX. These three inputs concern the
equivalence. The reverse proof does not need polynomial approximation.
The forward proof does not need compact restart or the joint limit.

## Source layout

- `Spine/Polynomial`, `Operator`, `Sharp` give the algebra, normalization,
  approximation estimate and signed time comparison.
- `Spine/Contraction`, `Coordinates`, `Native`, `Payment` connect Fourier
  coefficients, finite synthesis, rate decay and the exact action integral.
- `Spine/Duality`, `Fixed`, `Total` give the two directions of the evaluation
  bound, fixed-cutoff control and real supremum identity.
- `Spine/Uniform`, `Restart` handle compactness and the payment split.
- `main` assembles the implications and the cofinal countertest.

The finite-cutoff bound uses the decreasing quantity
2ν⁴ paid(t) + (2πN)² R² E(t). It gives the valid bound
(2πN)² R⁴/(2ν⁴). The N² factor explains why this step alone cannot furnish
the uniform estimate.

## Companion files

The native single-file edition `CX_LIOUVILLE_Prefix_r2.lean` flattens the modules in dependency order and
retains project imports. The Mathlib-only edition
`CX_LIOUVILLE_Standalone_r2.lean` reproduces the
static operator and its normalization, general estimates and countertest
implication. It does not import the native dynamical theorems. These editions
define overlapping names. Use one edition at a time.
