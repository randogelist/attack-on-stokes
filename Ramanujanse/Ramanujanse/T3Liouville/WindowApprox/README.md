# CX_LIOUVILLE · WindowApprox · PreLean r1

This additive extension targets `Ramanujanse` in
[randogelist/attack-on-stokes](https://github.com/randogelist/attack-on-stokes/tree/2dd0eb89fb5e67d20e41015a32dd33db1e4f6afc/Ramanujanse/Ramanujanse/T3Liouville).
The parent is the exact r2 source built on Leaner 3. Lean 4.33.0 and the
existing package manifest are unchanged. The new modules have undergone
static inspection only. The r2 build does not verify this extension.

## Endpoints

Under the namespace `T3Liouville`, for each fixed viscosity ν > 0,

- `WINDOW_APPROX` supplies the exact r2 proposition `WindowApprox ν hν`.
- `EVALUATION_NORM_EQ_TOTAL_ACTION_NATIVE` identifies the sharp evaluation
  norm at every canonical initial point in the energy ball.
- `CX_LIOUVILLE_IFF_UNIFORM_ACTION_NATIVE` removes the approximation input
  from the characterization by uniform Galerkin action.
- `NSE_B_OF_CX_LIOUVILLE_ALONE` derives smooth periodic existence for every
  smooth divergence-free mean-zero datum assuming the static estimate.
- `SCB_NOT_CX_LIOUVILLE_NATIVE` specializes the r2 obstruction.
- `CX_LIOUVILLE_IFF_NSE_B_OF_RESTART` keeps the compact restart family
  and joint convergence under NSE_B explicit for the reverse direction.

The proof below addresses polynomial approximation. It supplies no bound
uniform in the cutoff for the proposed CX itself.

## Construction

Fix the cutoff, energy radius R, time T ≥ 0 and tolerance ε > 0.
Write A = max(R,1). The field F is represented by real polynomials of
orders at least 1 and degrees at most 2. The rate q is a quartic polynomial.
Write Lp = Dp[F]. Every occurrence of L is realized by a polynomial built
using the product rule. No differentiability of a solution map with respect
to initial data is needed.

1. For a test p, M(p) is obtained by replacing each scalar by its absolute
   value and each coordinate by A, and keeping addition and multiplication.
   If |xᵢ| ≤ A u with 0 ≤ u ≤ 1 and p has order ≥ 4, then
   |p(x)| ≤ M(p) u⁴. Fix K > 0 bounding the masses of all coordinates of F.
   This exists because the active output axes form a finite set and the
   zero field elsewhere has representatives of mass zero.

2. Differentiation preserves the minimum order and gives
   deg(Lp) ≤ deg(p)+1 and M(Lp) ≤ K deg(p) M(p).
   For cₖ = hᵏ/k! and Bₖ = cₖ M(Lᵏr), this implies

       Bₖ₊₁ ≤ h K (deg(r)+k)/(k+1) Bₖ ≤ Bₖ/2

   whenever k ≥ deg(r) and hK ≤ 1/4. The comparison uses no division
   by Bₖ. The initial degree affects the finite prefix, while a single
   step length h works for every polynomial encountered.

3. Let x be any path with x′ = F(x) and a′ = q(x). For terminal test p
   set r = q + Lp. Use the same polynomial for both targets,

       P = p + ∑_{0 ≤ k < m} cₖ₊₁ Lᵏr,
       q + LP = ∑_{0 ≤ k ≤ m} cₖ Lᵏr.

   Apply scalar Taylor comparison on [0,h] to a(t)+p(x(t)) and r(x(t)).
   The two errors are bounded by cₘ₊₁ M(Lᵐr) u⁴ and Bₘ₊₁ u⁴ respectively.
   When 0 ≤ h ≤ 1 the first is at most Bₘ u⁴. Choose m so both bounds
   meet the required tolerance. Derivatives are used only for positive
   times and the functions in the derivative sequence are continuous at 0.

4. Split T into an integer j > T + 4TK of equal steps and prepend steps
   recursively, assigning half the available error to each of the two
   pieces. A time shift preserves the common amplitude u. Both errors
   telescope by the triangle inequality. Start with the syntactic quartic
   zero test q scaled by zero. The result is a single polynomial chosen
   before any path, with errors bounded by δu⁴ in value and derivative.

5. For the canonical trajectory use u = √E(0)/A. The coefficient energy
   is nonincreasing, so every coordinate stays within A u. Moreover
   u⁴ ≤ E(0)² ≤ Z(0)² = ν³ q(x(0)). Set δ = min(ε, ε/ν³).
   The value error is at most ε and the generator error at most
   ε q(x(0)), also when the initial state vanishes. The trajectory cost
   is exactly the existing r2 integral `paid`.

## Source and verification scope

The ZIP adds only `Ramanujanse/Ramanujanse/T3Liouville/WindowApprox`.
The native target is `+Ramanujanse.T3Liouville.WindowApprox.WorkCheck:leanArts`.
Its imports include all nine new Spine modules and the new main module.
A final example expands both the operator premise and the physical conclusion.

The native single file contains the same new proof with the existing
`Ramanujanse.T3Liouville.main` import. The Mathlib-only standalone file
isolates the general polynomial argument and the Fourier representation,
using the r2 definitions of the static coefficient formulas. It excludes
the native solution and NSE_B attachments. Use the three versions separately
because their declaration names overlap.
