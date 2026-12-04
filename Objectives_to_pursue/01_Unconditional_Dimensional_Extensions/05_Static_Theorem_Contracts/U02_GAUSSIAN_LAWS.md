# U02 · Fixed full-support Gaussian laws

## Target

```text
DIMENSIONAL_FIXED_GAUSSIAN_ON_C_INF_SIGMA_0
```

For every fixed finite dimension and domain, construct one centered Radon
Gaussian probability law with full support on the selected smooth probability
core.  The law is fixed before viscosity, horizon, cutoff and action budget are
varied.

## Probability cores

```text
Tᵈ : C∞_{σ,0}(Tᵈ; Rᵈ)
Rᵈ : S_σ(Rᵈ; Rᵈ)
```

The whole-space probability theorem is deliberately stated on solenoidal
Schwartz space.  A probability law on a larger `H∞` core would be a different
contract.

## Periodic construction

Choose a real transverse Fourier basis and strictly positive variances decaying
faster than every polynomial.  The resulting random series must satisfy:

1. almost-sure convergence in every smooth seminorm;
2. real conjugate symmetry;
3. absence of the zero mode;
4. transversality at every nonzero frequency;
5. centered Gaussian finite-dimensional marginals;
6. Radon probability on the smooth Fréchet space;
7. support equal to the entire periodic probability core.

## Euclidean construction

Use either:

- a solenoidal Hermite–Schwartz basis with rapidly decreasing positive
  variances; or
- a dense sequence in the separable nuclear Fréchet space with coefficients
  chosen to make the Gaussian series converge in every seminorm.

The result must prove:

1. almost-sure convergence in Schwartz topology;
2. centered Gaussianity under every continuous linear functional;
3. Radon probability;
4. full support on `S_σ(Rᵈ)`;
5. compatibility with the native Borel structure selected by U00/U01.

## Proposed source locations

```text
Spine/Dimensional/PeriodicGaussianCore.lean
Spine/Dimensional/EuclideanGaussianCore.lean
Spine/Dimensional/FixedGaussian.lean
```

## Proposed interface

For each domain expose a package containing at least:

```text
μ                    — the fixed measure
isProbabilityMeasure — total mass one
centeredGaussian     — Gaussianity and zero mean
fullSupport          — support μ equals the full selected core
borelCompatible      — native and analytical Borel structures agree
```

The common theorem may return the corresponding package by domain; it must not
identify the two underlying spaces.

## Non-conclusions

U02 does not prove:

```text
μ(D_T) = 1
μ(Reg∞) = 1
μ(GGH traces) = 1
```

Those are fixed-law coverage statements and remain in the frontier quarantine.
Likewise, a family of measures equivalent to a reference law in Measureman is
not the same statement as one prescribed law used by Strong Measureman.

## Acceptance conditions

- Every covariance coordinate is strictly positive.
- The law is independent of `ν`, `T`, cutoff and budget.
- Full support is proved in the declared smooth topology.
- Measurability of later action functions is not built into the definition of
  the law; it is proved by U07/U08/U12.
- No regularity event is assigned mass one in this package.

## Status

```text
Mathematics: on-paper unconditional
Static contract: frozen
Native probability formalization: open
Remote compilation: not run
```
