# U00 · Native dimensional context

## Target

```text
DIMENSIONAL_NATIVE_CONTEXT
```

U00 is a normalization layer, not a new analytical theorem.  It must collect
and relate the existing periodic and Euclidean models without replacing them.

## Fixed parameters

For every use, freeze:

```text
d : ℕ,       2 ≤ d
ν : ℝ,       0 < ν
T : ℝ,       0 < T
Ω : {periodic, euclidean}
```

The dimension is fixed but arbitrary.  Constants may depend on `d`, `Ω`, `ν`,
the Sobolev order and the Fourier convention.

## Periodic native side

Use the existing project objects:

```lean
ModifiedNSE.Physical.Field d
ModifiedNSE.Physical.Velocity d
ModifiedNSE.Periodic.Pressure d
ModifiedNSE.Periodic.Admissible
ModifiedNSE.Periodic.ClassicalOn
ModifiedNSE.Periodic.MaximalFront
ModifiedNSE.Periodic.Regular
```

The context must record:

- unit flat torus `UnitAddTorus (Fin d)`;
- real velocity and pressure;
- smoothness through Euclidean lifts of torus maps;
- divergence-free and mean-zero datum;
- normalized mean-zero pressure gauge;
- the lifetime convention `τ : ℝ≥0∞`;
- restriction from a longer classical window to a shorter one;
- equality of physical velocities and normalized pressures.

## Euclidean native side

Use the existing project objects:

```lean
ModifiedNSE.Euclidean.Datum d
ModifiedNSE.Euclidean.Velocity d
ModifiedNSE.Euclidean.Pressure d
ModifiedNSE.Euclidean.Evolution
ModifiedNSE.Euclidean.MaximalFront
ModifiedNSE.Euclidean.Regular
```

The context must record:

- `EuclideanSpace ℝ (Fin d)`;
- solenoidal Schwartz source datum for the current `ModifiedNSE` model;
- finite spatial slices and the kinetic-energy coordinate;
- compact-window Sobolev moments;
- the Euclidean pressure gauge used by the target theorem;
- lifetime and horizon restriction;
- equality modulo the physical equality notion used in the evolution record.

## Data-scope tags

The source module should expose explicit tags or propositions for:

```text
PeriodicSmoothCore
EuclideanSchwartzCore
EuclideanHInfinityEnergyCore
PeriodicEnergyCore
EuclideanEnergyCore
```

No definitional equality between these classes is requested.  Required maps
are inclusions, coercions or approximation theorems with their own hypotheses.

## Proposed source location

```text
Spine/Dimensional/NativeContext.lean
```

## Proposed declarations

The exact Lean encoding may use structures, namespaces, abbreviations or a
small family of records, but it must provide the following source-level API:

```text
periodicContext
  — identifies the periodic datum, solution, pressure and lifetime objects

euclideanContext
  — identifies the Euclidean datum, solution, pressure and lifetime objects

criticalDataOrder(d) = d/2 - 1
fouriermanOrder(d)   = (d-1)/2

periodic_restrict_classical
  — a classical solution on T restricts to every 0 < T' ≤ T

euclidean_restrict_evolution
  — an evolution of lifetime τ restricts to each smaller positive lifetime

periodic_regular_iff_top_lifetime

euclidean_regular_iff_top_lifetime
```

The last two declarations should reuse the existing native theorems rather
than reproving them under a parallel definition.

## Acceptance conditions

U00 is source-prepared only when:

1. every later contract imports one native context API;
2. periodic and Euclidean pressure conventions are explicit;
3. no larger data class is silently substituted for `Euclidean.Datum`;
4. no Euclidean cutoff range is called finite dimensional;
5. horizon restriction and lifetime order are fixed;
6. the module introduces no universal regularity assumption.

## Status

```text
Mathematics: normalization only
Static contract: frozen
Lean source: not yet prepared
Remote compilation: not run
Evidence promotion: none
```
