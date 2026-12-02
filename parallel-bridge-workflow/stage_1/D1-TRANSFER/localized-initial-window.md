# Initial comparison interval for localized periodic data

Let b be the smooth solenoidal mean-zero unit-torus datum and K its periodic skew potential from the Mejor dossier. Take b_L = div(chi(x/L) K). Expanding the derivative gives chi(x/L)b plus an O(1/L) bounded correction. Thus the b_L have a common L-infinity bound M and equal the periodic lift of b on every fixed ball for large L.

Use the whole-space bounded mild equation with the heat kernel and the Oseen kernel for the projected divergence. The latter has L^1 norm at most C(d) (nu t)^(-1/2). On the ball of radius 2M in L-infinity on [0,T] times R^d, the Duhamel map is a contraction for T sufficiently small in terms of M, nu and d. The same T works for all b_L and for the periodic lift. The whole-space finite-energy solution agrees locally in time with this mild solution by smooth local uniqueness, and its bounded mild representative continues on the common interval. The periodic mild solution remains periodic by translation invariance and uniqueness, and agrees with the lifted native periodic solution on this interval.

For any fixed finite Picard iteration the iterates converge uniformly on compact space-time cylinders, including t=0. For the heat term, compact agreement of the data and the uniform bound control the tail uniformly on 0 <= t <= T. For the nonlinear term, split the spatial integral outside a large ball and inside the ball. The tail is uniformly small because the Oseen kernel is bounded by C(d,nu)(sqrt(t-s)+|x-y|)^(-d-1) and the amplitudes are uniformly bounded. On the fixed ball use convergence of the prior iterates and the time-integrable L^1 kernel bound. The global contraction error tends to zero uniformly in L with the Picard iteration number, so pass to the mild solutions. Consequently the v_L converge to the native periodic lift on every fixed compact cylinder through the common initial time T.

On every unit cube and at every time in the interval the spatial L^(2d) norm is at most 2M. This gives the stronger uniformly local mixed bound, including the time modulus 2M |I|^(1/4) for all subintervals I. Extending the same uniform control to an arbitrary horizon under whole-space qualitative regularity is the open step. The energy of the localized data grows with L and cannot alone reset the bounded mild comparison on longer horizons. This is a mathematical proof outline without Lean verification.

## Quantitative comparison on bounded windows

Fix 0 < alpha < 1 and set ||f||_w = sup_x (1+|x|)^(-alpha)|f(x)|. The ratio of the weights at x and x-y is bounded by (1+|y|)^alpha. The weighted heat-kernel moment is bounded uniformly for 0 <= t <= H. The weighted Oseen-kernel moment is bounded by C(d,nu,H,alpha) t^(-1/2) for 0 < t <= H. Indeed its pointwise bound, integrated against (1+|y|)^alpha, has finite tail since alpha < 1. Rescale y = sqrt(t) z to obtain the stated time exponent.

Let v_L and U be the localized solution and the periodic lift on [0,H], both in the normalized whole-space mild class. Suppose the sum of their L-infinity amplitudes on this window is at most M, uniformly in L. The weighted initial difference is O(L^(-alpha)) because it vanishes on the inner ball and has bounded amplitude. For the weighted difference e(t) = ||v_L(t)-U(t)||_w, the mild formulas and tensor factorization give
    e(t) <= C_H L^(-alpha) + C_H M integral_0^t (t-s)^(-1/2) e(s) ds.
Taking suprema on successive intervals of length delta chosen with 2 C_H M sqrt(delta) < 1/2 yields sup e <= C_(H,M) L^(-alpha). On each interval the integral over earlier intervals is bounded by 2 sqrt(H) times their maximum e, and the same interval contribution is absorbed. Thus for every fixed compact ball the convergence is O(L^(-alpha)), uniformly through the common initial window and any longer window with the same amplitude control.

The estimate is a mathematical calculation without Lean verification. A uniform amplitude bound on arbitrary finite horizons under only whole-space qualitative regularity is still missing.

## Rate under the per-cube Serrin hypothesis

The amplitude condition can be replaced by the two hypotheses of per-cube-uniqueness.md. On each closed smooth prefix let both mild solutions be uniformly bounded in Y(I) = sup_Q ||u||_(L^4(I;L^(2d)(Q))) over unit lattice cubes, and require a common short-interval modulus for those norms. The periodic lift satisfies the modulus on the prefix by smoothness.

Use Y_w(I) = sup_Q (1+|center(Q)|)^(-alpha) ||u||_(L^4(I;L^(2d)(Q))) for 0 < alpha < 1. The proof of the bilinear estimate in per-cube-uniqueness.md gives
    ||B(f,g)||_(Y_w(I)) <= C_H ||f||_(Y(I)) ||g||_(Y_w(I)).
Indeed, when the weight is moved from the output cube to the weighted input cube, their ratio is at most (1+|center(Q)-center(Q')|)^alpha. The far-cube weights are therefore summable with exponent d+1-alpha. Nearby cubes and the time fractional integral retain the same bounds. The symmetric version follows by putting the weight on the other tensor factor.

The weighted initial heat term in Y_w is O(L^(-alpha)) by the weighted sup norm estimate. Subtract the mild formulas and take a finite partition where the two Y norms on each interval sum to less than 1/(2 C_H). The difference from the current interval is absorbed by the weighted bilinear bound. For the Duhamel memory from earlier intervals, use the same estimate over the full horizon with the tensor restricted to earlier times. Its bound is at most a fixed constant times the weighted norm of the earlier difference. Induction over the finite partition then gives a Y_w error of order L^(-alpha) uniformly on the prefix. In particular this is a rate in the Serrin norm on each fixed cube, with no uniform pointwise amplitude assumption.

The per-cube bound and short-interval modulus still need proofs on arbitrary finite horizons, and the calculation has no Lean verification.

## Consequence for a finite periodic endpoint

Assume A at the fixed dimension and viscosity. Each b_L is smooth, compactly supported and solenoidal, hence covered by A. Let T* be the lifetime of the periodic front. Suppose that for one H >= T* there is a sequence L increasing to infinity with both a uniform Y(0,H) bound and a common short-interval Y modulus. For every closed prefix h < T*, the weighted comparison gives convergence in the Serrin norm on the fixed unit cell. Thus the periodic front's norm on (0,h) is bounded by the common comparison bound, independently of h. Letting h increase to T* gives a finite Serrin norm on (0,T*), contradicting the higher-order continuation estimate if T* is finite.

Therefore any finite periodic endpoint would force every comparison subsequence on that horizon either to have unbounded per-cube Serrin norms or to lose the uniform short-interval modulus. In the second case, for some epsilon > 0 there are comparison indices, translated cubes, and intervals of lengths tending to zero with L^4_t L^(2d)_x norm at least epsilon on those intervals. This is a quantitative obstruction for this comparison construction. The all-cube control is still stronger than the original one-cell target.

## Native three-dimensional comparison data

For every smooth divergence-free lifted field b and R > 0, LocalizedDatum.lean constructs a divergence-free Schwartz datum equal to b on the closed ball of radius R with support in the closed ball of radius 3R. A fixed smooth map F(y) = χ(y)y equals the identity on the radius-two ball and vanishes outside the radius-three ball. At x = Ry the localized velocity is adj(DF(y)) b(RF(y)). The cofactor identity preserves zero divergence throughout the transition annulus. For bounded b, the fixed cofactor has bounded coefficients on its support, giving a velocity bound independent of R.

The theorem localized_wholeSpace_heat_comparison_of_A uses R = n+1 and the same viscosity ν to obtain a family of global Euclidean evolutions under the dimensional whole-space hypothesis. Their initial velocities agree with the periodic lift on every fixed compact set for sufficiently large n. The Gaussian linear heat evolutions converge uniformly on every bounded cylinder including time zero. For ‖x‖ ≤ D and 0 ≤ t ≤ H, the Gaussian averages sample identical velocities whenever D + √(2νH) ‖z‖ ≤ n+1. On the complement the uniform velocity bound controls the error, and its Gaussian measure tends to zero. The nonlinear evolution comparison and the near-endpoint local gradient estimate remain open.

## First quadratic correction

NonlinearComparison.lean compares the velocity products in the first Picard iterate on each fixed finite time interval. Both factors are the free heat evolutions of the chosen initial field. For output component i and transport index j, test their product against the backward heat evolution of the spatial derivative ∂j φi. Translation invariance and Fubini identify this pairing with a time, Gaussian-displacement and space integral. An integrable majorant is the absolute test derivative times the square of the common velocity bound. Dominated convergence gives the limiting pairing for every smooth compactly supported test and each terminal time. For divergence-free tests, the pressure term drops out of the weak momentum equation. The separate algebraic lemma leray_pair_transverse checks cancellation for the native projection against transverse Fourier tests, with the zero-frequency condition spelled out.

The native theorem localized_first_nonlinear_comparison_of_A uses the actual initial slices of global comparison evolutions. The proof covers one quadratic iterate. Convergence of the full nonlinear trajectories, and a sufficient near-endpoint estimate, remain open.

## Initial acceleration of the actual solutions

Fix a smooth compactly supported divergence-free field φ on ℝ³. WeakMomentum.lean pairs the physical momentum equation with φ. Integration by parts eliminates pressure, moves the two derivatives in the viscosity term onto φ, and writes transport as the integral of the products uᵢuⱼ against ∂ⱼφᵢ. These integrals depend only on the velocity on the closed support of φ. Both native formulations give this identity at each active time, including the right derivative at zero.

Under dimensional whole-space regularity at the same viscosity, localized_initial_acceleration_of_A constructs a single family of global Euclidean evolutions for the initial datum of a given periodic front. For each φ the initial velocities agree on its support for all sufficiently large localization radii. The tested physical accelerations at time zero are then exactly equal. The radius threshold may depend on φ. Positive-time identification of the two velocities and uniform local control near a proposed periodic endpoint remain open.

## Tested velocity on a finite interval

Write Mν(w,φ) for the integral of the products wᵢwⱼ against ∂ⱼφᵢ plus ν times the velocity paired with Δφ. For a smooth compact solenoidal test φ, both native solution contracts give an integrable scalar rate on every closed subinterval of their lifetimes. Integrating this rate from s to t gives the change in the velocity paired with φ. The proof in WeakMomentum.lean uses the fundamental theorem of calculus on each spatial line and Fubini on the compact time interval times the closed support of φ.

The theorem localized_velocity_difference_of_A selects global localized solutions vₙ under whole-space regularity at viscosity ν. For every fixed φ there is a localization index N such that for every n ≥ N and every t before the end of the periodic front u,

    ⟨vₙ(t) − u(t), φ⟩ = ∫₀ᵗ [Mν(vₙ(r), φ) − Mν(u(r), φ)] dr.

The radius threshold is uniform in t because it comes entirely from equality of the initial velocities on the support of φ. Proving that the integral tends to zero at a positive time still requires control of the actual transport and diffusion terms. The directional-gradient restart criterion below uses general scalar component tests. The vorticity argument at the end of this note gives a restart criterion using three compact solenoidal tests.

## Three-dimensional restart from one comparison slice

Let t be strictly before a finite periodic maximal time T at viscosity ν > 0. Suppose smooth whole-space comparison fields at t converge to the native lifted velocity against compactly supported smooth scalar tests, component by component. Use the fixed native unitCubeSobolevBump χ, equal to one on the unit cube and supported in the radius-three ball. Suppose each of the nine integrals of χ times the squared directional derivative of a velocity component is eventually bounded by M along the spatial approximation. Testing the velocities against the derivative of χ times a derivative of the smooth limit and integrating by parts transfers each bound to the limit. The sum controls native physicalDissipation by 9M.

Put R = max(9M, 0). The native Galerkin construction restarts the periodic slice for h = 1 / [16 (galerkinEnstrophyConstant / ν³ + 1) (R+1)²]. Gluing inside the common smooth interval forces h ≤ T−t. Thus finding one identified comparison slice with h > T−t suffices to contradict a proposed endpoint. A bounded M along times tending to T also suffices. The approximation index can depend on the chosen time. The predicates and proofs are in H0108DimensionalBridge.lean.

The missing physical implication is to obtain a slice beating this inequality from global solvability for all unforced whole-space Schwartz data, and to establish the required velocity identification for the actual localized solutions. The time bound is quantitative even when M grows toward T. An ordinary time-integral bound on enstrophy permits growth proportional to (T−t)^(−1/2), which has finite integral and the same scaling as the threshold. This explains why the energy identity by itself cannot finish this comparison.

## Restart using three vorticity tests

For a smooth periodic solenoidal slice u, integrate by parts on the fundamental cube to obtain D(u) = ∫cube ∑ᵢ<ⱼ (∂ᵢuⱼ − ∂ⱼuᵢ)². Here D is the native physical dissipation. Write χ for the fixed bump equal to one on the cube, with support inside the closed radius-three ball. Write Eχ(v) for the integral over the whole space of χ times the same sum of squares. For each of the three coordinate pairs put f = χ(∂ᵢuⱼ − ∂ⱼuᵢ) and φᵢⱼ = ∂ⱼf eᵢ − ∂ᵢf eⱼ. The test is compactly supported and divergence-free. Pairing any smooth velocity v with φᵢⱼ gives ∫ f(∂ᵢvⱼ − ∂ⱼvᵢ).

Expanding the nonnegative cutoff-weighted squared difference of the two vorticities gives

    D(u) ≤ Eχ(v) + 2 ∑ᵢ<ⱼ ⟨u − v, φᵢⱼ⟩.

For each observation time s, form the three tests from u(s) and hold them fixed while integrating the periodic and Euclidean momentum equations from zero to s. The sum of the three resulting integrals of the periodic rate minus the Euclidean rate is vorticityTestDeficit. Initial velocity agreement on the radius-three ball eliminates all three initial terms, simultaneously at every observation time. For each member n ≥ 2 of the localized family, the right side is the measured quantity B(s) = Eχ(vₙ(s)) + 2 vorticityTestDeficit(s). Expanding the square shows B(s) equals Eχ(u(s)) plus the cutoff-weighted squared difference of the two vorticities. A proposed finite endpoint T must satisfy localGalerkinTime ν (max B(s) 0) ≤ T − s.

Under dimensional whole-space regularity at this viscosity, take the fixed member n = 2. Its Schwartz datum agrees with the periodic datum on the radius-three ball and is supported in the radius-nine ball. Its global Euclidean velocity has continuous cutoff enstrophy at T. By the periodic restart bound D(u(s)) exceeds every fixed threshold as s approaches T. Consequently, for every L the signed deficit exceeds L at every sufficiently late s < T. VorticityComparison.lean and finite_front_forces_fixed_localized_deficit in H0108DimensionalBridge.lean verify this implication. To exclude the endpoint along this route one still needs a bound on the deficit, for example along a sequence approaching T. The tests depend on u(s), and the proof gives no uniform bound on their derivatives.
