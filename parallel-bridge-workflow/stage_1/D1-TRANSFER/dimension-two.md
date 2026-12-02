# D1-TRANSFER dimension two and comparison with Tao's 3D hypotheses

## Native periodic result

PlanarPeriodicRestart.lean proves `planar_NSE_B (ν : ℝ) (hν : 0 < ν) : AllDimensions.NSE_B 2 ν`. It constructs a single global classical velocity and normalized pressure for every native admissible datum on the unit two-torus.

Insert a zero velocity component and extend the datum constantly in the added spatial coordinate. The verified three-dimensional periodic Galerkin local-existence theorem provides a classical window. Translation of a solution in the added direction preserves the equation and both means. Native classical uniqueness then preserves the translation symmetry of the datum for both velocity and pressure. Projecting the two active velocity components gives the native 2D equation, including the right time derivative at zero. The result uses the 3D local theory at the original viscosity.

The unit length of the added periodic coordinate makes the extruded physical dissipation exactly the squared 2D gradient integrated over the unit square. The planar enstrophy estimate bounds this quantity by its initial value on every classical window. Each restart therefore has the same positive lifespan. Restarting halfway before the end of each window yields arbitrarily long windows. Uniqueness on overlaps assembles one pair that satisfies the native contract on every finite horizon.

The whole-space statement `AllDimensions.NSE_A 2 ν` still requires a global solution satisfying the native finite-energy and Fourier-moment contracts. Extending a nonzero planar field constantly in a third whole-space coordinate gives infinite energy.

## Dimension two

Fix nu > 0. For either solenoidal Schwartz velocity on R^2 or smooth solenoidal mean-zero velocity on T^2, take a local Sobolev solution and its normalized pressure. The data are in every H^m. The two-dimensional curl is scalar and satisfies dt omega + u dot grad omega = nu Delta omega. Its energy identity on each smooth interval is
    ||omega(t)||_2^2 + 2 nu integral_0^t ||grad omega(s)||_2^2 ds = ||omega(0)||_2^2.
The velocity energy identity gives ||u(t)||_2 <= ||u(0)||_2. Integration by parts or Plancherel, with div u = 0, gives ||grad u||_2 = ||omega||_2. These bounds are uniform on the maximal smooth interval.

The standard two-dimensional local H^1 theory gives a lifespan bounded below in terms of the H^1 norm and viscosity, with persistence of higher Sobolev regularity for smooth data. Restarting at a time less than that lower bound from any supposed finite endpoint extends the same solution by uniqueness. For an alternative continuation check, in d = 2 the Ladyzhenskaya estimate on the plane gives
    integral_0^H ||u||_4^4 dt <= C ||u(0)||_2^4 / (2 nu)
on every existing interval. On the unit torus use the mean-zero version of the same inequality. This is the Serrin pair (4,4).

On each compact time window the global solution is continuous into H^m for every m. These bounds give the Euclidean Fourier moments by Plancherel and the uniform energy bound by the energy identity. Recover pressure by the order-zero double Riesz multiplier on u tensor u, with zero mode set to zero on the torus. Sobolev multiplication at arbitrarily high order and the projected evolution give successive time derivatives in lower Sobolev orders, including from the right at zero. Sobolev embedding at arbitrarily high order gives velocity and pressure smooth on the closed half-line in the relative sense. Divergence and the torus mean are preserved by the projected equation. The physical momentum equation follows by adding the recovered gradient. This supplies one global pair on each domain, and the same periodic pair restricts to every finite window.

Thus the dimension-two equivalence follows by proving both universal native statements independently. The periodic existence argument now has a native Lean receipt. On the plane, the enstrophy and gradient estimates for existing native evolutions are checked; the existence and continuation step is open. For the 2D enstrophy mechanism see Gallay, https://doi.org/10.5802/afst.1558.

## Three-dimensional scope check

Tao's Localization and compactness paper, Theorem 1.20(iii), starts from Conjecture 1.9, which allows inhomogeneous periodic H^1 data. The Euclidean target is the mild H^1 conjecture for spatially smooth data, Conjecture 1.19. Part (iv) yields the homogeneous Schwartz conclusion via the inhomogeneous Schwartz conjecture. This would give an external route to the Euclidean 3D side under the stronger periodic assumption, after matching the native solution contract. The project's B hypothesis quantifies only over unforced periodic initial data, so it leaves the required forced periodic implication missing. Remark 1.22 refers to a reverse implication between the broader conjectures. Neither citation settles the registered unforced 3D equivalence. Source: https://arxiv.org/abs/1108.1165.

## Expanding-square approximation for the plane

For each whole-space datum `a` and radius `R > 0`, `PlanarExpandingSquares.lean` constructs a unit-torus datum using the coordinate map `zᵢ = R sin(2π yᵢ)`. The first velocity component has multiplier `cos(2π y₁)` and the second has multiplier `cos(2π y₀)`, with common factor `2πR`. Differentiating in the divergence gives a common multiplier times the divergence of `a`. Simultaneously reflecting both coordinates about 1/4 preserves the folded point and negates the velocity, giving exactly zero torus mean.

At each fixed positive viscosity, `expanding_square_solutions` gives a family of global native periodic velocity-pressure pairs. Rescaling their time-zero velocities to physical coordinates on squares of side `2πR` gives local uniform convergence to `a` as `R → ∞`. The finite bounds in `square_initial_energy` and `square_initial_gradient` apply to ordinary Lebesgue integrals over one entire physical square. They are uniform in `R ≥ 1`. Every point in the square is close to one of four folded centers in the precise sense that its distance to that center is at most `(π/2)‖z‖`. Schwartz decay about those centers gives the integral bounds.

For all radii at least one and all nonnegative physical times, `expanding_square_uniform_H1` bounds the sum of the ordinary-volume squared velocity and gradient integrals by one datum-dependent constant. The gradient estimate uses the periodic enstrophy inequality. The kinetic energy inequality follows by comparing the solution with the zero solution in the periodic velocity-difference estimate. The change of variables accounts for the area of a full physical square.

With physical side length `L = 2πR`, the velocity at `(t,x)` is `L⁻¹ u(t/L²,x/L)` and the pressure is `L⁻² p(t/L²,x/L)`. The theorem `square_physical_equation` verifies the divergence and vector momentum equations in the native Euclidean coordinates at the same viscosity, including the right derivative at time zero. The pairs are smooth on each finite physical time window.

In `PlanarWeakLimit.lean`, the weak momentum equation controls the time variation of velocity measured against each smooth, compactly supported solenoidal test. The bound is uniform in time and radius once the test support fits inside one cell. Given a countable list of such tests and closed finite time windows, `expanding_square_test_subsequence` extracts one strictly increasing sequence of radii indices for which all listed measurements converge uniformly. Each limiting measurement at zero equals the pairing with the prescribed Schwartz datum. The same solutions satisfy `∫_K |v(t,x+h)-v(t,x)|² dx ≤ |h|² E` on every fixed compact set for all sufficiently large radii, all times, and shifts of length at most one. The proof integrates the directional derivative on the segment and uses the physical cell gradient bound.

The theorem `expanding_square_weak_velocity` also constructs a single family of whole-plane L² velocities indexed by all nonnegative times. Extend the velocity on each physical cell by zero. The same ultrafilter of expanding integer radii gives weak L² convergence of the extended slices at every time, as tested against every L² vector field. The energy bound holds uniformly in time. Integration against the gradients of compact smooth scalar functions gives zero, and the initial velocity agrees with the prescribed datum on every compact smooth vector test. Pairings of the limit with compact solenoidal tests are Lipschitz in time.

Passing the quadratic term through the limit remains open. The proof still needs sufficient strong space-time convergence, recovery of the pressure, and verification of smoothness and all compact-window Fourier moments.
