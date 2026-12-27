# QUANTUM_EXCLUSION endpoint register

**Main anchors:** `MMSM`, `QUANTUM_EXCLUSION`  
**Branch:** `main` · **Tier:** B-Tier  
**MMSM is conditionally closed under `CX_quantum_exclusion`.**
The fixed-law zero-defect estimate itself remains open.

[Mathematical specification](../docs/QUANTUM_EXCLUSION.md) ·
[Machine register](QUANTUM_EXCLUSION.json) ·
[MMSM register](MMSM_ENDPOINTS.md) ·
[Aggregate source](../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/QUANTUM_EXCLUSION.lean)

## Exact boundary

For an action profile `A : Nat → D → ℝ≥0∞`, define the regularity domain by
finiteness at every positive finite horizon, the bad set as its complement,
and the exceptional measure as the original fixed law restricted to that set.

```lean
BTierLeanTreeMirror.QUANTUM_EXCLUSION.QUANTUM_EXCLUSION
```

With a probability law and measurable finite-action events, this source
theorem proves the equivalences

```text
exclusionMeasure μ A = 0
  ↔ ZeroDefect μ A
  ↔ μ (regularityDomain A) = 1
  ↔ every finite-horizon infinite-action event has measure zero.
```

The exact Lean signature is in `Measure.lean`. The table below gives the
status of each interface in the native application.

The native [`PW.equivalence`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMPhysical/MMSMPhysical/LocalNative/Deterministic/PW/main.lean) identifies MMSM with
[`CX_quantum_exclusion`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMQuantumExclusion/MMSMQuantumExclusion/Spine/Action.lean) for the same law family and
native flows. Before assuming CX, the selected trace image already equals
ordinary global regularity and the domain of finite action on every horizon.

## Public source layers

| ID | Module | Main declarations | Native status |
|---|---|---|---|
| `QE-D` | `Core` | `ActionProfile`, `finiteRegularity`, `regularityDomain`, `badSet`, set identities and measurability | Finite action is equivalent to survival strictly past the horizon. |
| `QE-M` | `Measure` | `exclusionMeasure`, `defect`, `ZeroDefect`, `QUANTUM_EXCLUSION` | The Gaussian law is constructed. Zero defect is assumed. |
| `QE-C` | `Certificates` | `CertificateFamily`, `SoundComplete`, `prefix_exhaust`, `domain_mass`, `defect_eq_one_sub_prefix_mass`, `zeroDefect_iff_prefix_full` | Optional route requiring a sound complete catalogue and full horizon mass. |
| `QE-B` | `MMSMBridge` | `coverage_of_quantum_exclusion`, `coverage_of_certificate_exhaustion`, `frontier_iff_quantum_exclusion_and_null_gap` | The representation gap is empty for the selected native model. |

Each module has prefix `BTierLeanTreeMirror.QUANTUM_EXCLUSION.`; certificate
methods have the additional namespace `CertificateFamily`.

## Ordered certificate mass

For the first `N + 1` certificate regions at horizon index `n`, the source
records

```text
μ(regularityDomain A) = inf_n sup_N μ(prefix n N)
defect μ A = 1 - inf_n sup_N μ(prefix n N).
```

The horizon is the outer operation. Soundness and completeness, measurable
regions, and antitone horizon events are explicit hypotheses. Monotonicity
of the action supplies antitone horizons through
`horizon_antitone_of_action`.

Enumeration by itself does not prove full mass, and these identities supply
no effective convergence rate.

## Connection to MMSM

Under native soundness, measurable selected admission, and exact
action-domain identification:

```text
MMSM frontier
  ↔ physical zero defect AND null regular-to-selected representation gap.
```

The all-cell source endpoints are:

```lean
BTierLeanTreeMirror.MMSM.MMSM_of_quantum_exclusion
BTierLeanTreeMirror.MMSM.MMSM_iff_quantum_exclusion_and_null_gap
```

The law is indexed only by dimension and domain. Viscosity-dependent events
are allowed, but a common null event for all real viscosities is not asserted.
A null physical exception can coexist with a nonempty exceptional set.

## Native-check boundary

The [MMSM evidence record](MMSM_ENDPOINTS.md#native-evidence) binds the
native application to the exact `MMSMPhysical.WholeThree.main` build and
its imports. The generic aggregate `BTierLeanTreeMirror` has a separate
build scope. This record makes no standalone aggregate or final
certification claim.
