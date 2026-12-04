# Expanding-period comparison on a prescribed smooth prefix

Fix a closed prefix [0,H] on which the whole-space solution u from Schwartz datum a is continuous into all H^k. Use canonical pressure p in the same class and time derivative u_t continuous into all H^k. Fix integer m > d/2 + 1. Set R = L/8 and choose a smooth cutoff chi_R equal to one on B_R and supported in B_(2R).

Correct the divergence of chi_R u with the scaled Bogovskii operator on the annulus R < |x| < 2R, applied to g_R = grad chi_R dot u. Its integral is zero because g_R = div(chi_R u). Use the operator that maps compactly supported smooth mean-zero inputs to compactly supported smooth fields, with the usual integer Sobolev estimates on a fixed annulus. For derivative orders j >= 1, scaling gives
    ||D^j B_R g_R||_2 <= C_j sum_(k=0)^(j-1) R^(1+k-j)||D^k g_R||_2.
For j = 0 the estimate is C R ||g_R||_2. The cutoff derivative contributes one inverse R. Leibniz and uniform Sobolev tails of u on [0,H] therefore give B_R g_R -> 0 uniformly in time in every H^j. The same applies after one time derivative since the operator is linear and time independent. Uniform tails follow from compactness of the image of the time interval in the corresponding H^k.

Set z_R = chi_R u - B_R g_R and p_R = chi_R p. Both fit strictly inside one periodic cell. The velocity is divergence-free and its integral is zero since every compactly supported divergence-free field has zero integral componentwise. By the cutoff estimates z_R -> u in C H^(m+2) and C^1 H^m, and p_R -> p in C H^(m+1). The residual
    F_R = dt z_R - nu Delta z_R + div(z_R tensor z_R) + grad p_R
tends to zero in C H^m by the Sobolev product estimate and the equation for u. On periodizing z_R, p_R and F_R onto Q_L, their ordinary-volume norms are unchanged by support inside the cell. The actual periodic initial datum a_L differs from z_R(0) by a quantity tending to zero in H^m on Q_L, using Schwartz decay of the noncentral copies and z_R(0) -> a in H^m.

For the periodic difference w = v_L - z_R, use the period-uniform H^m product bound and test the projected difference equation in H^m. With E = ||w||_(H^m)^2 one obtains E' <= C_H(E + E^2 + ||F_R||_(H^m)^2), where C_H is independent of L because z_R has a uniform H^m bound. Bootstrap E <= 1 on [0,H] and apply Gronwall. The initial error and the integral of the residual tend to zero, so E -> 0 uniformly and the bootstrap closes for large L. If the periodic solution is initially only local, its bounded H^m norm also allows continuation through H. Thus for every such closed smooth prefix the comparison solutions converge in local H^m and have a period-uniform Serrin bound. The constants can depend on the whole-space smooth solution on [0,H]. They give no bound through a putative singular endpoint.

This is a mathematical proof outline without Lean verification. For related periodic expansion see Robinson, https://doi.org/10.1088/1361-6544/ac2673. For the rescaled annular divergence solver see https://doi.org/10.1007/s00526-025-03197-x.

## A comparison norm that detects a finite endpoint

Assume B at the fixed dimension and viscosity, so every v_L used here is global by scaling the unit-torus conclusion. Fix a datum a, let T* be its native whole-space maximal time, and write S_L(H) for ||v_L||_(L^4(0,H;L^(2d)(Q_L))). For H < T*, the comparison above gives the stronger conclusion
    lim_(L -> infinity) S_L(H) = ||u||_(L^4(0,H;L^(2d)(R^d))).
Indeed, compare v_L to z_R on Q_L using the uniform H^m estimate and the uniform embedding into L^(2d). Extend z_R by zero outside Q_L, and compare its full-space norm to that of u by the cutoff convergence. Both differences tend to zero uniformly in time and hence in the L^4 time norm.

If T* is finite and H >= T*, then for every h < T* monotonicity gives S_L(H) >= S_L(h). Taking the lower limit in L and then h increasing to T*, the right hand side tends to infinity by the higher-order Serrin continuation estimate. It follows that S_L(H) tends to infinity, including at H = T*. These implications assume the smooth Sobolev hypotheses of the prefix argument and local restart theory. The native Euclidean evolution's compact Fourier moment bounds supply the uniform spatial H^k estimates on each prefix. To derive time continuity from the native contract alone one still needs the normalized projected equation and Sobolev persistence, or one can use the canonical front supplied by local Sobolev theory and check its maximality in the native class.

In particular, given B and the stated matching front theory, whole-space regularity for a is equivalent to finiteness of liminf_(L -> infinity) S_L(H) for every finite H. Integer H >= 1 suffice by monotonicity. This identifies the exact quantitative remaining claim for B implies A along this particular comparison family. It is a mathematical reduction without Lean verification and does not provide the required uniform estimate from B.
