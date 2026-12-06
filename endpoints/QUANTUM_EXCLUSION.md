# QUANTUM_EXCLUSION endpoint register

**Main anchors:** `MMSM`, `QUANTUM_EXCLUSION`  
**Branch:** `main` · **Tier:** B-Tier  
**Source:** prepared, uncompiled · **Native zero-defect closure:** open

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

The exact Lean signature is in `Measure.lean`. This register describes the
prepared source; it is not a compiler-exported or certified interface.

The separate analytical task is to prove `ZeroDefect μ A` for the
prescribed native Gaussian and identify `regularityDomain A` with ordinary
NSE global regularity. Neither assertion follows from the definition.

## Public source layers

| ID | Module | Main declarations | Required native input |
|---|---|---|---|
| `QE-D` | `Core` | `ActionProfile`, `finiteRegularity`, `regularityDomain`, `badSet`, set identities and measurability | Actual action and exact PDE continuation criterion |
| `QE-M` | `Measure` | `exclusionMeasure`, `defect`, `ZeroDefect`, `QUANTUM_EXCLUSION` | Fixed Gaussian realization and zero-defect estimate |
| `QE-C` | `Certificates` | `CertificateFamily`, `SoundComplete`, `prefix_exhaust`, `domain_mass`, `defect_eq_one_sub_prefix_mass`, `zeroDefect_iff_prefix_full` | Sound complete catalogue and full mass at each horizon |
| `QE-B` | `MMSMBridge` | `coverage_of_quantum_exclusion`, `coverage_of_certificate_exhaustion`, `frontier_iff_quantum_exclusion_and_null_gap` | Native identification and null selected-representation gap |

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

The package target remains `BTierLeanTreeMirror`; a focused source module is
`BTierLeanTreeMirror.QUANTUM_EXCLUSION.MMSMBridge`. No compiler request is
created by recording these names.

No native compiler worker is assigned to this revision. Lean, Lake, and
kernel checks must run only on a separately assigned E-backed WSL Leaner
worker. Current-source work pass, final certification, database admission,
and compiled theorem binary remain unestablished. Toolchain, dependency and
provider pins are unchanged.
