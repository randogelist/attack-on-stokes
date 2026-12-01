# Native FDSN gauged extension

**Status:** B-Tier native source route. The construction chain and three support layers are source-available at the exact pinned revision. No Lean compilation or theorem-level audit is claimed.

\[
\boxed{
\mathcal T_h(U,p,F)=
\left(U+h,\;p,\;F+\partial_t h-\nu\Delta h
 +(U\!\cdot\!\nabla)h+(h\!\cdot\!\nabla)U+(h\!\cdot\!\nabla)h\right).
}
\]

The native Lean definition is `MethbokeAddon.FDSN.residualForce` at `randogelist/Methboke@fb78468d9a9e3b6586b06b3461d485a4127a37e3`. It is an exact pressure-fixed action on the forced equation graph. It changes the force and is not a fixed-force or unforced symmetry.

## Source status

```text
construction chain       7/7   source available !=!
immediate support       12/12  source available !=!
deeper support          18/18  source available !=!
third support           24/24  source available !=!
fourth frontier         27 modules           OPEN
Lean verification                               0
```

Across the native route, 36 files are direct exact-revision copies and 25 supporting files are exact active references inside `LeanCutout/MethbokeFull/Material`.

## Endpoints

The eight indexed endpoint stages remain:

1. `native_residual_momentum_at`
2. `native_residual_momentum_on_open_slab`
3. `native_divergence_add_zero`
4. `tsupport_residualForce_sub_subset`
5. `admissiblePeriodicForce_residual`
6. `residualForce_joint_contDiff_of_common_timeSupport`
7. `localizedPair_exactRealization`
8. `FEFFERMAN_D_SPECTRAL_NONRIGIDITY`

## Seed policy and scope

The native gauge action and manufactured regular witnesses do not need the OpenAI seed package. The pinned OpenAI declarations remain optional providers of a singular seed satisfying the native `Seed` interface; they are not the definition or extraction root of FDSN.

The current Lean source is native to periodic three-dimensional operators and contracts. The algebraic formula is dimension-generic, but an all-dimensional Lean theorem still requires matching native adapters. The gauge construction does not manufacture a singular seed, and no forced result is an unforced counterexample.

[Machine register](FDSN_NATIVE_GAUGE.json) · [Third support](../LeanCutout/FDSN_NATIVE_GAUGE_THIRD_SUPPORT.md) · [Deeper support](../LeanCutout/FDSN_NATIVE_GAUGE_DEEP_SUPPORT.md) · [Immediate support](../LeanCutout/FDSN_NATIVE_GAUGE_SUPPORT.md)
