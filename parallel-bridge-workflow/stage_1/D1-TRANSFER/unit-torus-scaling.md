# Unit-torus reformulation of the expanding-period comparison

Let v_L solve on the centered torus of side L with the periodized Schwartz datum a_L. Define w_L(s,y) = L v_L(L^2 s, L y). It solves on the unit torus at the same viscosity, with datum b_L(y) = L a_L(L y). The pressure scales by L^2. The normalized torus means are zero, since div a = 0 and continuity of its Fourier transform at zero imply integral a = 0.

For every H > 0 the required comparison norm is exactly
    ||v_L||_(L^4(0,H;L^(2d)(Q_L)))
      = ||w_L||_(L^4(0,H/L^2;L^(2d)(T^d))).
The factors are L^(1-d/(2d)) in space and L^(-2/4) in time, so they cancel. For s_crit = d/2-1, Fourier scaling also gives
    ||b_L||_(homogeneous H^s_crit(T^d))^2
      = L^(-d) sum_(k in Z^d, k != 0) |2 pi k/L|^(d-2) |a_hat(k/L)|^2,
with Fourier convention a_hat(xi) = integral exp(-2 pi i x dot xi) a(x) dx. The sums are uniformly bounded and converge to the corresponding whole-space squared norm by the Schwartz Riemann sum. Inserting the factor |2 pi k|^(2s) instead shows that the homogeneous H^s norm scales like L^(s-s_crit) for nonzero a, for any s > s_crit.

The missing quantitative claim for this route is consequently a uniform critical space-time bound along a subsequence of this specific concentrating family on intervals of length H/L^2. Qualitative regularity of each b_L supplies a finite value at each L. The shrinking time interval is exactly offset by the spatial concentration and cannot supply uniformity by scaling alone. A fixed-H estimate that depends on a uniform higher Sobolev bound cannot be applied through this change of coordinates, since those norms grow with L.

## Uniform initial interval in the original coordinates

For any fixed m > d/2 the H^m norm of a_L, measured with ordinary volume on Q_L, is bounded uniformly in L >= 1. Its squared norm is the Schwartz Riemann sum L^(-d) sum_k (1+|2 pi k/L|^2)^m |a_hat(k/L)|^2.

The inhomogeneous H^m embedding into L^infinity and H^m product inequality have uniform constants on Q_L for L >= 1. For the embedding use Fourier Cauchy-Schwarz, where the squared constant is bounded by the supremum of L^(-d) sum_k (1+|2 pi k/L|^2)^(-m). This is finite by comparison with an integrable weight. For the product inequality distribute the weight (1+|2 pi k/L|^2)^(m/2) onto either factor in each convolution term, apply the l^1 * l^2 to l^2 bound, and apply the same bound on the unweighted l^1 norm of Fourier coefficients. With normalized Fourier coefficients the L^(d/2) factor in the ordinary-volume H^m norm cancels the L^(-d/2) factor from Cauchy-Schwarz.

For the projected unforced NSE, test in H^m and move the divergence onto u. For E = ||u||_(H^m)^2 the dissipative term absorbs half of the bound on ||u tensor u||_(H^m) ||grad u||_(H^m), giving E' <= C(d,m) E^2 / nu. With a uniform upper bound A > 0 on E(0), scalar comparison yields E <= 2A for 0 <= t <= nu/(2 C A) within each front. Take integer m > d/2 + 1 and use smooth persistence and continuation. Equivalently, construct the solution by contraction on this scale: the heat-projected divergence has H^m operator bound C (nu t)^(-1/2), independent of L, and the same algebra inequality gives a common local lifespan of order nu/A. The existing normalized periodic solution coincides on this window by local uniqueness.

Interpolate the uniform L^2 and L^infinity bounds to obtain uniform L^(2d) over this common window. Time integration then proves the comparison Serrin bound on that window, with a bound of order H^(1/4) times the uniform H^m norm. In the fixed unit-torus coordinates this is the corresponding interval [0,H/L^2]. Longer horizons still need a mechanism keeping the family uniformly controlled beyond successive restarts. This is a mathematical calculation without Lean verification.
