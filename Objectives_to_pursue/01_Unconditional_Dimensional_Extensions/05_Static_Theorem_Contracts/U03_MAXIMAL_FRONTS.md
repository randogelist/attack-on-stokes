# U03 · Local theory and maximal classical fronts

## Master target

```text
DIMENSIONAL_SMOOTH_MAXIMAL_CLASSICAL_FRONT
```

This target supplies maximal fronts independently on each domain.  It does not
use domain equivalence and does not assert infinite lifetime in dimensions
`d ≥ 3`.

---

## U03-T · Periodic maximal front

### Proposed declaration shape

```lean
DIMENSIONAL_PERIODIC_SMOOTH_MAXIMAL_CLASSICAL_FRONT
  (d : ℕ) (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
  (a : ModifiedNSE.Physical.Field d)
  (ha : ModifiedNSE.Periodic.Admissible a) :
  ∃ (τ : ℝ≥0∞) (u : ModifiedNSE.Physical.Velocity d)
    (p : ModifiedNSE.Periodic.Pressure d),
    ModifiedNSE.Periodic.MaximalFront ν a u p τ
```

The proof package must provide:

- positive local existence;
- uniqueness in the native classical class;
- compatible restriction to shorter horizons;
- persistence of all smooth spatial derivatives;
- normalized pressure recovery;
- maximal lifetime obtained from compatible local windows;
- continuation from bounded high Sobolev norm;
- equivalence between regularity and top lifetime.

### Existing structural anchor

```text
PriorityBase.ClassicalFront.periodic_of_compatible_windows
ModifiedNSE.Periodic.regular_iff_lifetime_top
```

These assemble compatible windows and identify top lifetime, but they do not by
themselves construct the local windows for every admissible datum.

---

## U03-R · Euclidean maximal front

### Proposed declaration shape

```lean
DIMENSIONAL_EUCLIDEAN_SMOOTH_MAXIMAL_CLASSICAL_FRONT
  (d : ℕ) (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
  (a : ModifiedNSE.Euclidean.Datum d) :
  ∃ (τ : ℝ≥0∞) (u : ModifiedNSE.Euclidean.Velocity d)
    (p : ModifiedNSE.Euclidean.Pressure d),
    ModifiedNSE.Euclidean.MaximalFront ν a u p τ
```

The proof package must provide:

- positive local existence for each solenoidal Schwartz datum;
- uniqueness and compatibility on overlaps;
- kinetic-energy control uniform over the union of windows;
- compact-window Sobolev moments;
- pressure recovery in the chosen Euclidean gauge;
- maximality and the top-lifetime characterization;
- continuation from the relevant high-Sobolev bounds.

### Existing structural anchor

```text
PriorityBase.ClassicalFront.euclidean_of_compatible_windows
ModifiedNSE.Euclidean.regular_iff_top
```

The existing union theorem explicitly requires a kinetic bound over the local
windows.  The new local-theory module must supply that hypothesis rather than
hide it in a common wrapper.

---

## U03-2D · Independent global specialization

### Targets

```text
DIMENSIONAL_PERIODIC_TWO_DIMENSIONAL_GLOBAL_REGULARITY
DIMENSIONAL_EUCLIDEAN_TWO_DIMENSIONAL_GLOBAL_REGULARITY
```

For `d = 2`, energy and enstrophy estimates must show that every native smooth
datum has top lifetime on its own domain.  These theorems are independent
native results and may later yield the two-dimensional domain-equivalence row
without constructing a physical transfer.

They must include:

- global velocity and pressure in the native records;
- uniqueness at the claimed solution class;
- exact initial trace;
- compatibility with U03-T/U03-R maximal fronts;
- the corresponding global restrictions on every finite horizon.

---

## Proposed source locations

```text
Spine/Dimensional/PeriodicMaximalClassicalFront.lean
Spine/Dimensional/EuclideanMaximalClassicalFront.lean
Spine/Dimensional/TwoDimensionalGlobalRegularity.lean
Spine/Dimensional/MaximalClassicalFront.lean
```

The final file should re-export the domain-specific theorems.  It should not
force one shared solution structure.

## Acceptance conditions

- Viscosity positivity is explicit.
- The datum type is the native type used by the conclusion.
- Finite and infinite lifetimes are both permitted in `d ≥ 3`.
- A continuation criterion is tied to the same physical front.
- The two-dimensional global theorem is not imported as a higher-dimensional
  statement.
- No QFB tail or cross-domain transfer is assumed.

## Status

```text
Mathematics: standard/on-paper unconditional
Existing abstract assembly: present
All-data native local-theory realization: open
Two-dimensional native global assembly: open
Remote compilation for these proposed targets: not run
```
