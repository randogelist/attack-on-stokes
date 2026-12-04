# U04 · Global cutoff reference families

## Master target

```text
DIMENSIONAL_GLOBAL_CUTOFF_REFERENCE
```

The master target consists of separate periodic Galerkin and Euclidean
Friedrichs constructions.  Both are global reference systems for the projected
equation; neither is automatically an exact solution of the full NSE.

---

## U04-T · Periodic global Galerkin reference

### Target

```text
DIMENSIONAL_PERIODIC_GLOBAL_CUTOFF_REFERENCE
```

For every fixed finite `d ≥ 2`, positive viscosity and admissible smooth datum,
construct a native tower

```lean
ModifiedNSE.PeriodicGalerkinTower ν (ModifiedNSE.Physical.coeff a)
```

with the physical cutoff convention used by the target theorem.

The accompanying contract must prove:

1. exact projected initial coefficients;
2. reality, transversality and zero-mode exclusion;
3. the projected ODE at every cutoff;
4. existence for all physical times;
5. the projected kinetic-energy identity or inequality;
6. continuous dependence on the projected datum on compact time intervals;
7. smooth dependence in time;
8. exact horizon restriction;
9. commutation of the cutoff with the Stokes and Leray operators;
10. reconstruction of the physical reference field `v_N`;
11. identification of the full-equation residual
    `R_N = (I-P_N) B(v_N,v_N)`;
12. support of `R_N` above the cutoff;
13. continuity or Borel measurability of the dimensional action `F_N(a,T)`.

Finite-dimensional ODE arguments are valid here because the periodic lattice
ball contains finitely many modes.

---

## U04-R · Euclidean global Friedrichs reference

### Target

```text
DIMENSIONAL_EUCLIDEAN_GLOBAL_CUTOFF_REFERENCE
```

For every fixed finite `d ≥ 2`, positive viscosity and
`a : ModifiedNSE.Euclidean.Datum d`, construct

```lean
ModifiedNSE.Euclidean.FriedrichsFamily ν a
```

and a reconstructed band-limited velocity reference satisfying the projected
full-space equation.

The accompanying contract must prove:

1. exact cutoff initial Fourier transform;
2. reality and solenoidality almost everywhere;
3. support in the continuous frequency ball;
4. projected convolution equation and its integrability;
5. existence for all physical times;
6. finite-energy control preventing finite-time escape;
7. compact-time Sobolev control by Bernstein-type bounds;
8. continuous dependence on the datum;
9. exact horizon restriction;
10. full-equation residual and its high-frequency support;
11. Borel/continuous action `F_N(a,T)` on the declared source topology.

A bounded frequency ball in `Rᵈ` contains continuously many frequencies.  The
construction must use band-limited functional analysis and energy estimates,
not a finite-dimensional ODE claim.

---

## Common action contract

For `d ≥ 3`, set

```text
s_d = d/2 - 1
r_d = (d-1)/2.
```

For `d=2`, retain `s_2=0`, `r_2=1/2`.  Define in each domain

```text
F_N(a,T) = ν⁻³ ∫₀ᵀ ||v_N(t)||_{Ḣ^{r_d}}⁴ dt,
```

with the whole-space low frequencies carried by the separate kinetic coordinate
where required.  The theorem should establish finiteness at each fixed cutoff
and finite horizon; no uniform bound in `N` is claimed.

## Exact residual warning

The projected reference generally satisfies

```text
∂t v_N + ν A v_N + P_N B(v_N,v_N) = 0,
```

while the full equation has residual

```text
R_N = (I-P_N)B(v_N,v_N).
```

Therefore global regularity of each cutoff reference is not exact full-NSE
regularity for the original datum.  U06 and U07 are the required residual and
continuation bridges.

## Proposed source locations

```text
Spine/Dimensional/PeriodicCutoffReference.lean
Spine/Dimensional/EuclideanCutoffReference.lean
Spine/Dimensional/CutoffAction.lean
```

## Existing anchors

```text
ModifiedNSE.PeriodicGalerkinTower
ModifiedNSE.Periodic.cutoffCharge
ModifiedNSE.Euclidean.FriedrichsFamily
ModifiedNSE.Euclidean.cutoffCharge
ModifiedNSE.Euclidean.angularFourier
ModifiedNSE.Euclidean.rhs
```

The existing structures specify much of the projected equation.  The new
contracts additionally require global existence, energy, reconstructed fields,
residuals and action continuity at the exact dimensional scope.

## Acceptance conditions

- Exact Fourier normalization matches U00/U01.
- The full residual is explicit.
- The Euclidean range is never called finite dimensional.
- Energy estimates are attached to the same reference family.
- No exact full-NSE conclusion is inferred from a fixed cutoff.
- No QFB tail or universal action bound is assumed.

## Status

```text
Mathematics: on-paper unconditional at fixed cutoff
Static contract: frozen
Native existence/energy/reconstruction package: open
Remote compilation: not run
```
