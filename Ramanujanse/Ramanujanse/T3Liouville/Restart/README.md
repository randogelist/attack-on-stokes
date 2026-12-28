# CX_LIOUVILLE ↔ NSE_B · R08 and R09 · PreLean r1

**Status** — Native source candidate. Static inspection only. No worker result
or certification is claimed for this extension. The proof concerns the equivalence.
The truth of either universal statement remains open.

The target in `main.lean` is

```lean
theorem CX_LIOUVILLE_IFF_NSE_B_NATIVE {ν : ℝ} (hν : 0 < ν) :
    CX_LIOUVILLE ν ↔ NSE_B ν
```

The two propositions are the existing weighted polynomial estimate and
global smooth periodic NSE for every smooth, solenoidal, mean-zero datum.
The logical index n represents physical spherical cutoff N = n+1.
The forward implication uses the existing native WindowApprox theorem.
The new reverse implication constructs the restart data that the existing
`CX_LIOUVILLE_IFF_NSE_B_OF_RESTART` consumes.

## R08 · A compact set with smooth limit points

Write E for coefficient energy, D for squared gradient norm, and Z for
squared Laplacian norm. At each radius R > 0 the only initial bound is
D(0) ≤ R² on the projected state. The unprojected datum can vary with N.

1. `Smooth.lean` applies the local cubic enstrophy inequality on the
   common interval ending at T = localGalerkinTime ν (R²). It bounds D
   throughout this slab and the time integral of the order-two Sobolev
   energy. From that seed, averaging on a preceding half interval and
   the shifted linear energy inequality bound every fixed Sobolev order
   at the same endpoint T. The constants may depend on the order.
2. `Compact.lean` closes the set of actual states at T in
   `TorusSobolev 1`. Its order-two bound gives compactness by the native
   H² to H¹ inclusion. Continuity of each Fourier coefficient and the
   inherited bounds at all orders give smooth physical data at all limit
   points. Reality, solenoidality and vanishing mean pass to the limit.
   The representative b(z) has Fourier coefficients exactly z on the
   closure. Its value outside that set is immaterial.
3. `Split.lean` constructs the translated Galerkin solution at the same
   cutoff. Uniqueness and the derivative of the payment give
   paid(a,t) = paid(a,T) + paid(b(z),t−T) for t ≥ T. The first payment
   is uniformly bounded by `Cost.lean`. With D ≤ B, the derivative of
   2ν⁴ paid + B E equals 2νD(D−B) ≤ 0.

The choice of `nativeRestart` uses positive viscosity and radius only.
In particular, smoothness of every center of the compact set follows
before using NSE_B. This avoids an additional global flow construction
for arbitrary rough H¹ data.

## R09 · Changing cutoff and changing initial state

Assume NSE_B. At a fixed center z in the compact set use its smooth
representative a. If y tends to z within this set, the projected initial
gradient error for b(y) against a is bounded by ‖y−z‖² in H¹ for every N.
The filter is the product of atTop and the relative neighborhood filter.

1. `Stable.lean` compares the Galerkin solution of the perturbed datum
   against a fixed smooth front for a. On [0,T] the gradient error
   square d satisfies d′ ≤ C(d + d³) + A/N². Both constants are
   independent of the perturbation. For positive initial tolerance δ,
   choose the cutoff so A/N² < δ. The barrier 2δ exp((2C+1)t) stays
   below one and the requested tolerance for sufficiently small δ.
2. `Window.lean` uses the error estimate and the H² projection tail of
   each smooth reference slice to obtain strong H¹ convergence. Dominated
   convergence gives a finite limit of the real payments for each T > 0.
3. `Late.lean` obtains D ≤ η eventually, uniformly over projected
   initial states with D(0) ≤ M. The energy identity gives a small point
   by averaging. Below a positive threshold the spectral gap absorbs
   the cubic growth term and propagates the bound. This step uses no NSE_B.
4. `Tail.lean` bounds all further payments by η M /(2ν⁴) using the
   same energy comparison as R08. Thus each precision admits one common
   finite horizon. The total payments form a Cauchy filter in the reals.
5. `Joint.lean` applies this result to the concrete R08 projection map.
   The result is the original `CompactRestart.Joint`, with a finite
   limit at each center. A value formula for that limit is unnecessary.

The compact-cover theorem and the fixed-cutoff estimates now supply
`UniformAction`. The polynomial estimate follows from the existing
`estimate_of_uniform_action`. No SCB witness, open CX, compactness
postulate or separately supplied joint-limit theorem enters the biconditional.

## Native package and checks

- Project basis [attack-on-stokes at e3e8e97e](https://github.com/randogelist/attack-on-stokes/tree/e3e8e97e3575785327943c504abd48756935ea53/Ramanujanse/Ramanujanse/T3Liouville)
- Package `Ramanujanse` with its existing Lean 4.33.0 dependencies
- Target `+Ramanujanse.T3Liouville.Restart.WorkCheck:leanArts`
- The archive adds only `Ramanujanse/Ramanujanse/T3Liouville/Restart/`.
  No package settings, parent modules or dependency locks change.
- `WorkCheck.lean` checks the public declarations and gives three
  consumers for the shared restart, the uniform action bound and the
  positive-viscosity equivalence.
- The companion native file flattens the extension into a single file
  with project imports. Use it separately from the multi-file package.
  The Mathlib-only standalone file isolates the scalar limiting and
  compact-cover argument under explicit abstract inputs.

The local smoothing and perturbation proofs adapt the project's
`WeakFouriermanB.LocalGalerkinBounds`,
`SingularClosure.CriticalPositiveTimeHighOrder` and
`EhrenfestObstruction.CanonicalErrorInequality` to the required uniform
quantifiers. No existing named estimates have been strengthened in place.
