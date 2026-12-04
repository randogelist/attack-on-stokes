# Common unconditional dimensional substrate · U00–U14

This package contains the results that should be available before any universal coverage, obstruction witness, or cross-domain transfer is attempted.

## Dependency order

```text
U00 → U01 → U03 → U04 → U05 → U06 → U07 → U08 → U09 → U10
       └→ U02 ───────────────────────────────┬→ U12 → U14
U05 + U06 → U11                             └→ U14
U09 + openness → U13
```

## U00 · Native context

Freeze one context record carrying:

```text
dimension d
domain Ω
viscosity ν
horizon T
data core
critical Sobolev scale
Fourier normalization
Leray projector and Stokes operator
pressure gauge
solution records
restriction and equality notions
```

Acceptance requires that every downstream theorem imports this context or a canonical specialization of it.

## U01 · Smooth Fourier cores

### Torus

Construct the Fréchet equivalence

```text
C∞_{σ,0}(Tᵈ) ≃ rapidly decreasing real transverse Fourier coefficients.
```

### Whole space

Construct the closed solenoidal Schwartz subspace and its Fourier characterization. Then separately provide the inclusion and approximation interface into the larger finite-energy `H∞_σ` core used by GGH.

No nonlinear regularity conclusion may be transported by density alone.

## U02 · Fixed Gaussian laws

Construct one centered full-support Gaussian probability law on each selected smooth probability core:

```text
C∞_{σ,0}(Tᵈ)
S_σ(Rᵈ).
```

The law is fixed before viscosity, horizon, budget, or cutoff is varied.

## U03 · Maximal classical fronts

For `m>d/2+1`, construct the unique maximal strong solution with persistence, pressure recovery, and continuation. Prove compatibility across high Sobolev orders.

For `d=2`, supply the global theorem directly on both domains.

## U04 · Cutoff references

Build the periodic Galerkin and Euclidean band-limited reference families with exact residuals. Keep the two implementations separate:

```text
Tᵈ: finite-dimensional lattice cutoff.
Rᵈ: infinite-dimensional band-limited evolution.
```

## U05 · Critical estimates

Realize the product estimate at

```text
s_d=d/2-1,
r_d=(d-1)/2,
```

and the linearized Stokes response controlled by the `L⁴_t Ḣ^{r_d}` action. Whole-space low frequencies must remain visible in the norm.

## U06 · Residual suppression

Prove polynomial decay of the initial cutoff error and nonlinear residual. The negative forcing order in three dimensions is legitimate only because the residual is spectrally high.

## U07 · Action dichotomy

Establish the exact relationship between cutoff action and the regular window `D_T`:

- finite/sublogarithmic action plus residual control gives continuation;
- existing regularity gives convergence of cutoff references and actions;
- failure of regularity forces the registered escape rate.

The strongest valid equivalence should be recorded, but never strengthened to universal regularity.

## U08 · Measurable sections

Build measurable sections

```text
S_(M,T)={a:F_*(a,T)≤M}
```

that exhaust `D_T`, respect horizon restriction, and carry a cost compatible with the selected GGH witness model.

## U09 · Sectioned GGH isomorphism

For each finite action layer, identify the exact physical trajectory with its same-trace GGH quotient class. Required components:

- native Stokes coordinates;
- Duhamel map;
- two-sided linear response;
- strict fixed-point margin;
- exact trace and pressure;
- uniqueness;
- bi-Lipschitz section estimates;
- budget and horizon compatibility.

This is the central unconditional representation theorem. Its target is the already regular domain.

## U10 · Horizon compatibility

Use uniqueness to form a projective family over integer horizons. The output is a global representative exactly for data already possessing compatible regular solutions. The selected project witness type must be identified explicitly.

## U11 · Weighted net-tail characterization

Construct a signed high-frequency net-inflow criterion and prove that its vanishing/subcriticality gives the stated continuation/admission conclusion. This theorem may characterize regularity; it may not assume the universal grouped-charge bound it is meant to test.

## U12 · Probability-event identity

Express regularity on a finite window as an exact event involving normalized cutoff actions. Prove Borel measurability and the identity/reduction. The theorem does not estimate the probability.

## U13 · Ehrenfest alternative

Under native openness, local charts, and the registered Osgood observable, prove:

```text
missing datum
↔ first accessible radial endpoint
→ graph-norm escape and divergent oriented flux.
```

This is an alternative law. Existence of a missing datum remains outside it.

## U14 · Major_Major reduction

Instantiate the abstract E0–E6 skeleton up to the exact two supplies:

```text
fixed-law finite-window coverage
selected global GGH realization.
```

The reduction should expose these assumptions rather than hide them.

## Package completion signal

This package is structurally complete only when all U00–U14 statements have:

1. exact theorem signatures;
2. domain-specific implementations;
3. no imported M7/M8/cross-domain assumptions;
4. native project adapters;
5. remote compilation evidence for an explicitly assigned worker;
6. theorem-level audit evidence.
