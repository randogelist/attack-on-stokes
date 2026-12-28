# SCB_LIOUVILLE_ESCAPE · PreLean r2

For fixed viscosity ν > 0, assume the existing stopped commutator bound
`MethbokeAddon.EhrenfestObstruction.StoppedCommutatorBound ν`. The candidate
derives a single smooth, divergence-free, mean-zero periodic datum a and
a single radius R > 0 for which the real evaluation norms tend to +∞.
The initial point at cutoff N = n+1 is always the spherical projection
of this same a.

The native proof requires the existing
[WindowApprox r1 sources](https://github.com/randogelist/attack-on-stokes/tree/70936f7ccd2f837bd8b793af37aadf0e281ad75d/Ramanujanse/Ramanujanse/T3Liouville)
in the Ramanujanse package on Lean 4.33.0. This extension has been checked
statically only. The earlier worker build applies to its dependencies.
Existence of a stopped witness remains open.

## PreFix r2

The 23 theorem statements and the definition of `initialProjection` are
unchanged from r1. The source now supplies the clock horizon and projection
indices explicitly. Direct inequalities handle the normalized estimate
and the signed approximation error. A single application of classical
choice selects the sequence.

`WorkCheck` lists all 22 public theorems and the projection definition.
Its first example keeps the given stopped datum and combines the normalized
evaluation and the generator bound on one tail of the cutoff sequence.
Its second expands the quantifiers for signed divergence. Both examples
await elaboration on the native worker.

## Main results

- `SCB_LIOUVILLE_ESCAPE_FOR_DATUM` keeps the supplied datum, reciprocal
  scale, drift constant γ and thresholds. The real cutoff payments up to
  1/γ tend to +∞. For a suitable R, every sequence of radii Sₙ ≥ R gives
  the same norm divergence at the projected initial points.
- `SCB_LIOUVILLE_ESCAPE` gives one datum and one radius, with membership
  in the gradient ball for every cutoff and divergence along all cutoffs.
- `SCB_LIOUVILLE_COUNTERTESTS` chooses a sequence of polynomials pₙ before
  any evaluation budget is specified. The signed values pₙ(Pₙ₊₁a) tend to
  +∞. Each pₙ is a unit test on the energy ball of radius R+n and on the
  fixed ball of radius R. Every fixed positive test radius is covered
  eventually.
- `SCB_LIOUVILLE_NORMALIZED` supplies polynomials wₙ with no terms below
  degree four and wₙ(Pₙ₊₁a) = 1 eventually. For each S > 0 and ε > 0,
  all sufficiently large n satisfy

      |Lₙ wₙ(y)| ≤ ε ‖∇y‖₂⁴ / ν³     for every phase point with ‖y‖₂ ≤ S.

- `SCB_NOT_CX_VIA_ESCAPE` contradicts the uniform operator estimate at
  radius R using ε = 1/(C+1), where C is the proposed bound there.

## Proof

1. A maximal lifetime beyond 1/γ would yield an initial classical front
   strictly past the stopped clock. The imported SCB barrier excludes it.
   XRegular gives eventual escape of each finite action budget at the
   endpoint itself. The cutoff integral is individually finite, so the
   conversion from extended to real values is exact.
2. Nonnegativity bounds each payment by the total cutoff action.
   The initial Bessel bound puts all spherical projections in one
   gradient ball. WindowApprox identifies the total action with the
   polynomial evaluation norm on every admissible energy ball.
3. At cutoff n choose a test on the ball of radius R+n within 1/(n+1)
   of the supremum. Reversing the sign gives a positive large evaluation.
   A zero-scaled quartic also realizes the distinguished zero in the
   supremum set. The choices use classical selection, so this is an
   existence proof and gives no numerical search procedure.
4. Scaling by the inverse signed evaluation gives the normalized tests.
   The evaluation is positive eventually. No lower bound is needed at
   the finitely many earlier indices.

## Files

The ZIP adds only `Ramanujanse/Ramanujanse/T3Liouville/SCBEscape`.
Its single native target is
`+Ramanujanse.T3Liouville.SCBEscape.WorkCheck:leanArts`.

`SCB_LIOUVILLE_ESCAPE_Prefix_r2.lean` contains the same extension in one
file with project imports. `SCB_LIOUVILLE_ESCAPE_Standalone_r2.lean`
contains the Mathlib-only static operator argument, starting from divergence
of the evaluation norms. Only the native editions derive that divergence
from SCB. Use the editions separately because declaration names overlap.
