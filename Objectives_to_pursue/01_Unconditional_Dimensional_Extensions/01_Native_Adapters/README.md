# Native adapters · U15–U17

The analytical dimensional theorems do not enter the project automatically. This package identifies them with the exact Lean/project objects used by the frontier.

## U15 · Type, norm and cutoff adapters

### Data types

Provide explicit equivalences or embeddings for:

- periodic smooth solenoidal mean-zero fields;
- whole-space solenoidal Schwartz fields;
- whole-space finite-energy `H∞_σ` fields;
- energy data used by Leray–Hopf/QFB statements;
- forced smooth data and force classes.

Each adapter must preserve the exact properties consumed downstream: reality, transversality, zero mean, finite energy, derivatives, and topology.

### Sobolev norms

Calibrate:

- Fourier phase and `2π` normalization;
- homogeneous periodic norms with the zero mode removed;
- inhomogeneous whole-space norms and their low-frequency coordinate;
- critical orders `d/2-1` and `(d-1)/2`;
- Stokes graph weights, especially the `ν⁻¹` forcing weight;
- trace contractivity and interpolation constants.

### Cutoffs

Distinguish:

- periodic finite lattice projectors;
- Euclidean band projectors;
- smooth Friedrichs projectors where needed;
- physical cutoff indices used by historical endpoints.

Prove commutation, convergence, support, and residual identities in the exact native representation.

### Solutions and gauges

Match analytical velocity/pressure records to native structures. Pressure equality must be stated in the selected gauge, not inferred from velocity equality without the recovery theorem.

### Required output

A single adapter index should map every standard theorem object to:

```text
native type
native theorem/definition
direction of equivalence or inclusion
scope
losses or extra hypotheses
```

## U16 · Native grouped-charge comparison

The proposed weighted net-tail criterion aggregates signed nonlinear inflow before taking the positive part. Native QFA sources may use grouped sectors or a different charge normalization.

Required steps:

1. define the frequency-resolved signed charge;
2. prove the exact lift between base and weighted orders;
3. compare modewise and grouped formulations;
4. establish the direction actually needed for admission;
5. preserve sign before positive-part truncation;
6. prove measurability and integrability of the resulting charge;
7. state separately any universal charge bound.

The comparison theorem must not silently assume that a native grouped charge decomposes modewise.

## U17 · Selected global GGH-model identification

The physical projective family of exact windows must be matched to the selected global GGH witness type.

Required contracts:

- every selected witness has one exact original trace;
- restriction of a selected witness is a selected witness;
- compatible finite-horizon physical hits define a selected global witness;
- equality on overlaps is measured in the physical/native equality relation;
- pressure gauges agree under restriction;
- the readout of the global witness equals the common initial datum;
- soundness places the datum in the ordinary global regularity domain;
- same-trace quotienting removes auxiliary witness choices without asserting raw-witness injectivity.

The torus `PhysicalFamily` construction may supply one specialization. Whole-space and arbitrary-dimensional identification remain separate obligations.

## Adapter completion order

```text
A15.1  data and Fourier conventions
A15.2  Sobolev and graph norms
A15.3  cutoff projectors and residuals
A15.4  solution/pressure records
A15.5  finite-horizon GGH witnesses
A16    grouped-charge comparison
A17    selected global model
```

No adapter receives `!=!` from static inspection. The sign is reserved for its matching remote pass and evidence scope.
