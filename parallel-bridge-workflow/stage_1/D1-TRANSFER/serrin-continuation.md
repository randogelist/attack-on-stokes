# Serrin bound to H1 continuation for the native fronts

On a smooth prefix in dimension d >= 2, test the unforced equation against -Delta u. The pressure term vanishes by solenoidality. Write X = ||grad u||_2 and Y = ||Delta u||_2. Holder bounds the nonlinear term by ||u||_(2d) ||grad u||_(2d/(d-1)) Y. The interpolation inequality
    ||grad u||_(2d/(d-1)) <= C_d X^(1/2) Y^(1/2)
holds on R^d and holds on the fixed unit torus using zero mean of each derivative. On the plane at d = 2 use the L4 interpolation inequality directly. For d >= 3 interpolate L2 with L^(2d/(d-2)) and use the homogeneous Sobolev estimate. Plancherel bounds the Hessian norm by Y.

Young's inequality with conjugate exponents 4/3 and 4 gives a bound of (nu/2) Y^2 + C_d nu^(-3) ||u||_(2d)^4 X^2. Consequently
    d/dt X^2 + nu Y^2 <= C_d nu^(-3) ||u||_(2d)^4 X^2.
From any positive time t0 strictly inside a native front, Gronwall bounds both sup X^2 and the integral of Y^2 up to a putative finite endpoint, provided the L^4_t L^(2d)_x norm stays finite there. Together with the energy bound this gives uniform H1 control.

For d <= 3 one can now use a uniform H1 restart lifespan, with smooth persistence and canonical pressure, to match the native continuation contract. For d >= 4 this proof must use the Serrin continuation theorem itself or a suitable higher-order restart estimate. H1 is critical in dimension four and supercritical in higher dimensions, so an H1 bound alone gives no dimension-independent restart step. The estimate isolates exactly where the extra continuation input enters. It is a mathematical calculation without Lean verification.

## Higher-order continuation in every finite dimension

For an integer m > d/2 + 1, use the spatial multiplier D^m with symbol |xi|^m. Equivalently sum the order-m partial derivative energies with multinomial weights. In the divergence form of the equation, integrate the outer derivative of div(u tensor u) by parts. The pressure term vanishes. The order-m nonlinear pairing is bounded by
    ||D^m(u tensor u)||_2 ||D^(m+1)u||_2.
The integer-order Sobolev product estimate bounds the first factor by C ||u||_(2d) ||D^m u||_(2d/(d-1)). This estimate follows termwise by Holder and Gagliardo-Nirenberg interpolation between the undifferentiated L^(2d) norm and the top derivative L^(2d/(d-1)) norm. For a term with derivative orders j and m-j, the two interpolation parameters j/m and (m-j)/m add to one. On the fixed torus one can use the inhomogeneous version of this estimate and replace the top Sobolev norm by its homogeneous counterpart using mean zero of u. On the plane one uses the homogeneous inequality.

Interpolate the top derivative as in the H1 estimate, now with X = ||D^m u||_2 and Y = ||D^(m+1)u||_2. Young's inequality again gives
    d/dt X^2 + nu Y^2 <= C_(d,m) nu^(-3) ||u||_(2d)^4 X^2.
Start at any smooth time t0 inside the front. A finite Serrin integral bounds the full H^m norm uniformly up to the endpoint, since the low frequencies are controlled by the L2 energy. The standard local H^m theory at m > d/2 + 1 has a uniform restart lifespan under that bound. Its uniqueness glues the restart to the existing front. Smooth persistence provides a single smooth pair through the overlap. In whole space, the smooth finite-energy restart obeys the ordinary energy identity and high Sobolev bounds on compact subwindows. The normalized pressure is recovered by the Riesz multiplier and its gradient agrees on the overlap. In the periodic case use the zero-mean pressure. Thus this higher-order estimate supplies a mathematical route to native continuation in each fixed finite dimension.

For formalization the remaining reusable ingredients are the Sobolev product and interpolation estimates on both domains, the differentiated energy identity, and local H^m existence with uniqueness and smooth persistence. The comparison Serrin bounds themselves remain open.
