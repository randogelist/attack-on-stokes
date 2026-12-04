# U01 · Smooth solenoidal Fourier cores

## Master target

```text
DIMENSIONAL_SMOOTH_SOLENOIDAL_FOURIER_CORE
```

The master target is assembled from distinct periodic and Euclidean theorems.

---

## U01-T · Periodic Fourier core

### Target name

```text
DIMENSIONAL_PERIODIC_SMOOTH_SOLENOIDAL_FOURIER_CORE
```

For every fixed finite `d ≥ 2`, identify smooth real mean-zero solenoidal
fields on `Tᵈ` with rapidly decreasing coefficient families satisfying

```text
â(-k) = conjugate(â(k))
â(0) = 0
k · â(k) = 0.
```

The theorem must include:

1. coefficient extraction from every `ModifiedNSE.Periodic.Admissible` datum;
2. rapid decay in every polynomial weight;
3. conjugate symmetry and transversality;
4. inverse Fourier synthesis;
5. exact recovery of the original field;
6. continuity of extraction and synthesis in the full smooth Fréchet topology;
7. preservation of the real, divergence-free and zero-mean conditions.

### Existing anchors

```text
PriorityBase.PR01
AttackOnStokes.Bridges.D2_TORUS
AttackOnStokes.Bridges.PriorityBaseDimensional.fourierCoordinates
ModifiedNSE.Periodic.Admissible
ModifiedNSE.Physical.coeff
```

The arbitrary-dimensional result may reuse the coordinate-prime indexing, but
prime labels are an encoding device and not a replacement for the physical
lattice or its convolution law.

---

## U01-R · Euclidean Fourier core

### Target name

```text
DIMENSIONAL_EUCLIDEAN_SCHWARTZ_SOLENOIDAL_FOURIER_CORE
```

For every fixed finite `d ≥ 2`, identify `ModifiedNSE.Euclidean.Datum d` with
its Schwartz Fourier transform.  The theorem must establish:

1. Fourier transform is a continuous automorphism of the vector-valued
   Schwartz space;
2. the solenoidal subspace is closed;
3. `ξ · â(ξ) = 0` almost everywhere characterizes solenoidality;
4. the real-field condition gives the correct conjugate reflection;
5. Fourier inversion recovers the original datum;
6. the Leray multiplier preserves the selected Schwartz and Sobolev classes;
7. the convention at `ξ = 0` is harmless and explicitly separated from the
   almost-everywhere multiplier statement.

### Existing anchors

```text
AttackOnStokes.Bridges.D2_EUCLID
AttackOnStokes.Bridges.PriorityBaseDimensional.fourierCoordinates
ModifiedNSE.Euclidean.Datum
ModifiedNSE.Euclidean.angularFourier
ModifiedNSE.Euclidean.leray
```

---

## U01-SCOPE · Schwartz-to-GGH core adapter

### Target name

```text
DIMENSIONAL_SCHWARTZ_TO_HINF_SIGMA_DENSE
```

The project uses a larger whole-space GGH data core than the current
`ModifiedNSE.Euclidean.Datum`.  Supply an explicit continuous inclusion

```text
S_σ(Rᵈ) → H∞_σ(Rᵈ) ∩ L²
```

and a dense approximation statement in each declared finite family of Sobolev
seminorms.  The adapter must state exactly which topology is used.

This theorem does **not** transfer global regularity from Schwartz data to the
larger class.  It only supplies the data-space comparison needed by later
native GGH adapters.

---

## Proposed source locations

```text
Spine/Dimensional/PeriodicSmoothCore.lean
Spine/Dimensional/EuclideanSmoothCore.lean
Spine/Dimensional/DataScopeComparison.lean
```

## Assembly theorem

Only after U01-T, U01-R and U01-SCOPE exist should the project expose a common
summary proposition:

```text
DIMENSIONAL_SMOOTH_SOLENOIDAL_FOURIER_CORE
```

The summary must preserve separate domain conclusions; it should not force a
single coefficient type over counting and Lebesgue frequency measures.

## Acceptance conditions

- Exact physical Fourier normalization is recorded.
- Mean-zero removes the periodic zero mode.
- Euclidean low frequency is not discarded by a homogeneous shorthand.
- Extraction and synthesis are inverse maps at the claimed topology.
- The scope adapter is not used as a nonlinear regularity theorem.

## Status

```text
Mathematics: on-paper unconditional
Static contract: frozen
Native Lean realization: open
Remote compilation: not run
```
