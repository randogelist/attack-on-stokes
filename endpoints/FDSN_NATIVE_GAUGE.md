# Native FDSN gauged extension

**Status:** B-Tier native source route. The complete seven-module direct chain is now copied at the exact pinned revision; no Lean compilation or theorem-level audit is claimed.

## Primary action

For a forced NSE trajectory \((U,p,F)\) and a smooth solenoidal correction \(h\) with the required support and trace conditions, use

\[
\boxed{
\mathcal T_h(U,p,F)
=
\left(
U+h,\;
p,\;
F+\partial_t h-\nu\Delta h
 +(U\!\cdot\!\nabla)h
 +(h\!\cdot\!\nabla)U
 +(h\!\cdot\!\nabla)h
\right).
}
\]

The native Lean definition is `MethbokeAddon.FDSN.residualForce` at
`randogelist/Methboke@fb78468d9a9e3b6586b06b3461d485a4127a37e3`.

This is the primary FDSN construction spine. It is an exact pressure-fixed action on the forced equation graph. It changes the force, so it is not a symmetry of fixed-force or unforced NSE.

## Native endpoint chain

| ID | Endpoint | Source declaration | Role |
| --- | --- | --- | --- |
| FG01 | `FDSN_NATIVE_GAUGE_POINT` | `native_residual_momentum_at` | Exact pointwise equation for \(U+h\). |
| FG02 | `FDSN_NATIVE_GAUGE_SLAB` | `native_residual_momentum_on_open_slab` | Exact equation on the smooth preterminal slab. |
| FG03 | `FDSN_NATIVE_GAUGE_DIVERGENCE` | `native_divergence_add_zero` | Solenoidal correction preserves incompressibility. |
| FG04 | `FDSN_NATIVE_GAUGE_LOCALITY` | `tsupport_residualForce_sub_subset` | Force correction has no larger temporal support than \(h\). |
| FG05 | `FDSN_NATIVE_GAUGE_ADMISSION` | `admissiblePeriodicForce_residual` | Compact preterminal correction produces an admissible periodic force. |
| FG06 | `FDSN_NATIVE_GAUGE_JOINT_SMOOTH` | `residualForce_joint_contDiff_of_common_timeSupport` | Smooth parameter families with common temporal support. |
| FG07 | `FDSN_NATIVE_LOCALIZED_EXACT_REALIZATION` | `localizedPair_exactRealization` | Same initial datum and pressure, exact realization, compact corrections, preserved terminal behavior. |
| FG08 | `FDSN_NATIVE_SEED_TO_FAMILY` | `FEFFERMAN_D_SPECTRAL_NONRIGIDITY` | An admitted periodic seed generates the canonical FDSN family. |

## Direct source chain — 7/7 `!=!`

```text
ResidualForce          !=!
  → ResidualLocality   !=!
  → ResidualAdmission  !=!
  → JointResidual      !=!
  → LocalizedResidual  !=!
  → FamilyRealization  !=!
  → Main               !=!
```

All seven modules are direct exact-revision copies in the consumer repository. Their supporting imports are also available through the exact pinned `MethbokeFull` submodule, but independent transitive direct-copy closure is still open.

## Seed policy

The native gauge action and the native manufactured regular witnesses do not need the OpenAI seed package.

The pinned `openai/NavierStokesAndEuler` declarations are retained only as optional providers of a singular seed satisfying the native `Seed` interface. Once such a seed is admitted, the native FDSN chain constructs the gauged family, preserves the initial datum and pressure, localizes the velocity and force corrections, and agrees with the original seed after the perturbation support.

\[
\boxed{
\text{optional singular seed}
\longrightarrow
\text{native FDSN gauge}
\longrightarrow
\text{native exact FDSN family}.
}
\]

The external seed is not the definition of FDSN and is not the primary extraction root.

## Source and cutout scope

```text
randogelist/Methboke
fb78468d9a9e3b6586b06b3461d485a4127a37e3
```

Primary native source root:

```text
LeanCutout/MethbokeFull/Material
```

Direct copies:

- `FDSN/ResidualForce.lean`
- `FDSN/ResidualLocality.lean`
- `FDSN/ResidualAdmission.lean`
- `FDSN/JointResidual.lean`
- `FDSN/LocalizedResidual.lean`
- `FDSN/FamilyRealization.lean`
- `FDSN/Main.lean`

The next source task is the supporting-import frontier of these seven modules, not further discovery of the native gauge spine.

## Scope boundary

The current Lean source is native to the periodic three-dimensional operators and contracts. The algebraic formula itself is dimension-generic, but a genuine all-dimensional Lean theorem still requires matching \(n\)-dimensional operators, function spaces, smoothness, divergence, pressure, and support adapters.

The gauge construction does not manufacture a singular seed. It transports and enriches a seed already satisfying the source contract. No forced result is an unforced counterexample.

[Machine-readable register](FDSN_NATIVE_GAUGE.json) · [Cutout receipt](../LeanCutout/FDSN_NATIVE_GAUGE_CUTOUTS.md) · [Forced theorem chapter](../docs/FORCED.md) · [Forced frontier](FORCED_FRONTIER.txt)
