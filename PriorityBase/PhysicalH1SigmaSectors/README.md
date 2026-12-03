# `sum_norm_physicalH1SigmaSector_sq`

[Native declaration](../../LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/PhysicalH1SigmaSectors.lean#L142) · [Lean assembly](../CanonicalIdentities/PriorityIdentities/PhysicalH1SigmaSectors.lean)


## Dimension and domain

For a real divergence-free H¹ field on ℝᵈ or on the unit torus 𝕋ᵈ, let Pₚ keep the Fourier frequencies whose coordinate magnitudes are in the order specified by a permutation p of the d axes. Sort by decreasing magnitude, using the smaller axis index first at a tie. Every frequency, including zero, belongs to exactly one sector. The squared inhomogeneous H¹ norms satisfy

$$
\sum_{p\in S_d} \lVert P_p u\rVert_{H^1}^2 = \lVert u\rVert_{H^1}^2.
$$

The Euclidean realization uses the order-one Bessel potential with squared Fourier weight $1+4\pi^2|\xi|^2$. The periodic realization uses normalized Haar measure and the L² norm of the velocity and its first derivatives. On both domains the Fourier projections preserve reality and the solenoidal condition.

Build the domain-indexed theorem and its three-dimensional sector comparison from `PriorityBase/CanonicalIdentities` with the pinned Lean toolchain.

```sh
lake build +PriorityIdentities.DimensionalH1Sectors +PriorityIdentities.H1SectorThree
```

[Domain-indexed theorem](../CanonicalIdentities/PriorityIdentities/DimensionalH1Sectors.lean) · [Euclidean construction](../CanonicalIdentities/PriorityIdentities/EuclideanH1Sectors.lean) · [Periodic construction](../CanonicalIdentities/PriorityIdentities/PeriodicH1Sectors.lean) · [Original six-sector comparison](../CanonicalIdentities/PriorityIdentities/H1SectorThree.lean)
