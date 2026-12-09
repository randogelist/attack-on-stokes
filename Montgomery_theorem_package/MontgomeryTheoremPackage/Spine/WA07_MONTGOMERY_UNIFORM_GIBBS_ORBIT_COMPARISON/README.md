# WA07 — uniform Gibbs/orbit comparison

This folder owns the active singular ordinary Montgomery root.

Prepared source:

- `Definitions_uncompiled.lean` — finite harmonic packets, actual block
  pressure, normalized Bessel I0, full-torus pressure, critical request class,
  and the single uniform comparison proposition.
- `Endpoint_uncompiled.lean` — exact WA07 facade with no opaque target-supply
  field.
- `ActualZetaPackets_uncompiled.lean` — actual Mathlib critical-line zeta zeros,
  analytic-multiplicity occurrences, signed high-shell packets, Fejér
  positive-face packets, and the concrete canonical WA07 family.
- `B-Tier.txt` — indexed upper, recurrence, Bessel-relation, and Master donor
  derivations.

The intended ordinary route is

```text
AX02_RH + WA07
  -> WA04 -> WA01
  -> WA05 -> WA02
  -> WA05 + cubic sign transfer -> WA03
  -> MONTGOMERY_MAXIMAL_PNT
```

The current open analytical leaf is the directional signed nonzero-mode Bessel
relation zero-loss estimate at the critical packet/tilt ranges.  The source in this
folder is prepared but uncompiled.


## Current narrowest research leaf

Supporting source/documents now include:

- `BesselBounds_uncompiled.lean` — positivity plus exact finite I0 theorem targets and pressure consequences.
- `PhaseDefects_uncompiled.lean` — nonnegative weighted defects and cubic sign transfer.
- `PressureReceivers_uncompiled.lean` — exact block-pressure attainment and Gibbs-to-phase-hit receiver.
- `UpperPersistence_uncompiled.lean` — deterministic packet Lipschitz/persistence estimates.
- `RELATION_ZERO_LOSS.md` — signed integer-relation cloud normal form.
- `BESSEL_GRAM_NORMAL_FORM.md` — canonical Bessel-vector Rayleigh/free-energy normal form.

The active research leaf is equivalently:

```text
WA07_BESSEL_GRAM_FREE_ENERGY_ZERO_LOSS
=
CRITICAL_DIRECTIONAL_BESSEL_RELATION_ZERO_LOSS
```

All other listed WA07 subgoals are finite/theorem-port or receiver work.


## Refined proof frontier

Additional prepared sources:

- `CriticalScale_uncompiled.lean` — fixed-slack critical time exponents and double-log conversion.
- `RelationLattice_uncompiled.lean` — exact integer relations and quarter-phase compatibility.
- `SectorProjections_uncompiled.lean` — exact decomposition of canonical WA07 into upper and fixed-slack face laws.
- `HighShellMoment_uncompiled.lean` — critical growing even-moment target.
- `HighShellTupleFrontier_uncompiled.lean` — matched-multiset / signed off-diagonal tuple decomposition.
- `FaceSaturation_uncompiled.lean` — deterministic torus-saturation target and face receiver.
- `EXACT_RELATION_MIXING_SPLIT.md` — exact-relation versus near-relation/mixing decomposition.
- `ELI_FACE_DONOR.md` — fixed-slack Lamzouri ELI MGF donor calibration.

The current narrowest research leaf is:

```text
WA07-H_CRITICAL_HIGH_SHELL_OFF_DIAGONAL_SIGNED_LOSS
```

The positive-face sector has a known conditional ELI donor at tilt
`H/log H` and block scale `exp(H^(1+1/(r+1)))` for each fixed slack
`r`. This does not make WA07 unconditional because ELI is itself open.

The high-shell leaf requires growing moment/order
`k_h ~ log(Y h)`. Current fixed-order prime-uniformity results do not supply
this moving-order estimate.
