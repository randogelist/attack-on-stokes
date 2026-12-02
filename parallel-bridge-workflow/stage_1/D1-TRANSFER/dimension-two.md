# D1-TRANSFER dimension two and comparison with Tao's 3D hypotheses

## Dimension two

Fix nu > 0. For either solenoidal Schwartz velocity on R^2 or smooth solenoidal mean-zero velocity on T^2, take a local Sobolev solution and its normalized pressure. The data are in every H^m. The two-dimensional curl is scalar and satisfies dt omega + u dot grad omega = nu Delta omega. Its energy identity on each smooth interval is
    ||omega(t)||_2^2 + 2 nu integral_0^t ||grad omega(s)||_2^2 ds = ||omega(0)||_2^2.
The velocity energy identity gives ||u(t)||_2 <= ||u(0)||_2. Integration by parts or Plancherel, with div u = 0, gives ||grad u||_2 = ||omega||_2. These bounds are uniform on the maximal smooth interval.

The standard two-dimensional local H^1 theory gives a lifespan bounded below in terms of the H^1 norm and viscosity, with persistence of higher Sobolev regularity for smooth data. Restarting at a time less than that lower bound from any supposed finite endpoint extends the same solution by uniqueness. For an alternative continuation check, in d = 2 the Ladyzhenskaya estimate on the plane gives
    integral_0^H ||u||_4^4 dt <= C ||u(0)||_2^4 / (2 nu)
on every existing interval. On the unit torus use the mean-zero version of the same inequality. This is the Serrin pair (4,4).

On each compact time window the global solution is continuous into H^m for every m. These bounds give the Euclidean Fourier moments by Plancherel and the uniform energy bound by the energy identity. Recover pressure by the order-zero double Riesz multiplier on u tensor u, with zero mode set to zero on the torus. Sobolev multiplication at arbitrarily high order and the projected evolution give successive time derivatives in lower Sobolev orders, including from the right at zero. Sobolev embedding at arbitrarily high order gives velocity and pressure smooth on the closed half-line in the relative sense. Divergence and the torus mean are preserved by the projected equation. The physical momentum equation follows by adding the recovered gradient. This supplies one global pair on each domain, and the same periodic pair restricts to every finite window.

Thus the dimension-two equivalence follows by proving both universal native statements independently. This is a mathematical contract check using classical local theory and persistence. It has no Lean receipt. For the 2D enstrophy mechanism see Gallay, https://doi.org/10.5802/afst.1558.

## Three-dimensional scope check

Tao's Localization and compactness paper, Theorem 1.20(iii), starts from Conjecture 1.9, which allows inhomogeneous periodic H^1 data. The Euclidean target is the mild H^1 conjecture for spatially smooth data, Conjecture 1.19. Part (iv) yields the homogeneous Schwartz conclusion via the inhomogeneous Schwartz conjecture. This would give an external route to the Euclidean 3D side under the stronger periodic assumption, after matching the native solution contract. The project's B hypothesis quantifies only over unforced periodic initial data, so it leaves the required forced periodic implication missing. Remark 1.22 refers to a reverse implication between the broader conjectures. Neither citation settles the registered unforced 3D equivalence. Source: https://arxiv.org/abs/1108.1165.
