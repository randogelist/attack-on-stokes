# Native FDSN gauged extension

**Status:** B-Tier native source route. The seven-module construction chain and its first two support layers are source-available at the exact pinned revision. No Lean compilation or theorem-level audit is claimed.

## Primary action

\[
\boxed{
\mathcal T_h(U,p,F)=
\left(U+h,\;p,\;F+\partial_t h-\nu\Delta h
 +(U\!\cdot\!\nabla)h+(h\!\cdot\!\nabla)U+(h\!\cdot\!\nabla)h\right).
}
\]

The native Lean definition is `MethbokeAddon.FDSN.residualForce` at
`randogelist/Methboke@fb78468d9a9e3b6586b06b3461d485a4127a37e3`.
It is an exact pressure-fixed action on the forced equation graph. It changes the force and is not a fixed-force or unforced symmetry.

## Native endpoint chain

| ID | Source declaration | Role |
| --- | --- | --- |
| FG01 | `native_residual_momentum_at` | Exact pointwise equation for \(U+h\). |
| FG02 | `native_residual_momentum_on_open_slab` | Exact equation on the smooth preterminal slab. |
| FG03 | `native_divergence_add_zero` | Solenoidal correction preserves incompressibility. |
| FG04 | `tsupport_residualForce_sub_subset` | Force correction has no larger temporal support than \(h\). |
| FG05 | `admissiblePeriodicForce_residual` | Compact preterminal correction produces an admissible periodic force. |
| FG06 | `residualForce_joint_contDiff_of_common_timeSupport` | Smooth parameter families with common temporal support. |
| FG07 | `localizedPair_exactRealization` | Same initial datum and pressure, exact realization, compact corrections, preserved terminal behavior. |
| FG08 | `FEFFERMAN_D_SPECTRAL_NONRIGIDITY` | An admitted periodic seed generates the canonical FDSN family. |

## Source status

```text
construction chain       7/7   direct copies       !=!
immediate support       12/12  source available   !=!
deeper support          18/18  source available   !=!
next unique frontier    24 modules                OPEN
Lean verification                                 0
```

Across the native route, 17 files are now direct exact-revision copies: seven chain modules, four immediate-support modules, and six deeper-support modules. Twenty remaining support files in the two registered layers use exact active references inside `LeanCutout/MethbokeFull/Material`.

## Seed policy

The native gauge action and manufactured regular witnesses do not need the OpenAI seed package. The pinned `openai/NavierStokesAndEuler` declarations are retained only as optional providers of a singular seed satisfying the native `Seed` interface.

\[
\boxed{
\text{optional singular seed}
\longrightarrow
\text{native FDSN gauge}
\longrightarrow
\text{native exact FDSN family}.
}
\]

The external seed is not the definition or extraction root of FDSN. The gauge construction itself does not manufacture a singular seed.

## Scope boundary

The current Lean source is native to periodic three-dimensional operators and contracts. The algebraic formula is dimension-generic, but an all-dimensional Lean theorem still requires matching \(n\)-dimensional operator, function-space, smoothness, divergence, pressure, and support adapters. No forced result is an unforced counterexample.

[Machine register](FDSN_NATIVE_GAUGE.json) · [Deeper support](../LeanCutout/FDSN_NATIVE_GAUGE_DEEP_SUPPORT.md) · [Immediate support](../LeanCutout/FDSN_NATIVE_GAUGE_SUPPORT.md) · [Direct chain](../LeanCutout/FDSN_NATIVE_GAUGE_CUTOUTS.md)
