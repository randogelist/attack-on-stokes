# Dimension packet D04 · `T⁴` and `R⁴`

## Objective

Build the first genuinely higher-dimensional critical package, with critical data order one and trajectory order three-halves.

## Native scope

```text
d = 4
s_d = 1
r_d = 3/2
Ω ∈ {T⁴,R⁴}
ν > 0
```

## Common structural chain

All U00–U17 packages should be realized without importing a three-dimensional regularity theorem:

```text
Fourier core
→ maximal front
→ cutoff references
→ critical Stokes estimates
→ residual suppression
→ action dichotomy
→ measurable sections
→ sectioned GGH representation of D_T
→ compatible global representation of already regular data.
```

## QFB restart route

For a Leray–Hopf path, energy and integrated gradient control can locate a time with small `Ḣ¹` norm in the dimension-four critical normalization, provided the exact interpolation and small-data theorem are supplied.

The target theorem must include:

- a finite domain-calibrated cutoff;
- a good trace before every later restart time;
- continuation of the same weak path;
- smoothness at the restart;
- energy equality from the restart;
- weak–strong uniqueness of the future.

The numerical cutoff and constants must be derived in the project’s Fourier convention.

## Weak Fourierman

Use the budget

```text
∫ ||u(t)||_{Ḣ^(3/2)}^4 dt
```

or its exact Fourier equivalent. Prove the corresponding Serrin continuation in both domains and glue to the same-domain QFB tail.

## GGH

The critical Stokes graph and Duhamel product must be calibrated at `s=1`. Compact suspension of lower-dimensional data is not enough: target perturbations and the target response norm must be controlled in dimension four.

## Measureman

Construct the fixed law and equivalent Gaussian families on the selected smooth cores. Keep the probability of the regularity event separate from the Gaussian size calculation.

## Domain equivalence

Build the same-domain maximal-front/Fourier reductions. Do not infer either physical transfer from the three-dimensional case.

## Forced FDSN

Periodic suspension and manufactured regular witnesses are structural. Pure `R⁴` finite-energy singular-family transfer requires its own correction and target-class exclusion.

## Completion criterion

D04 structural closure proves exact dimensional characterizations and representation of the already regular domain. Universal dimension-four regularity is not part of this package unless separately proved.
