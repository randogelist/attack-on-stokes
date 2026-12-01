# Native FDSN gauge cutouts — Batch 63

**Static source extraction only.** `!=!` does not mean Lean verification or theorem closure.

## New cut

`!=!` [`MethbokeAddon.FDSN.ResidualLocality`](Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualLocality.lean)

Exact source:

```text
randogelist/Methboke@fb78468d9a9e3b6586b06b3461d485a4127a37e3
Material/MethbokeAddon/FDSN/ResidualLocality.lean
```

The copied text reproduces the exact existing Git blob identity
`9309f862ee7eb6a45850af2988478e1514113158`. No separate content hash was computed.

## What this adds

The native gauge lane now has a direct source copy for the locality and support layer:

- `residualForce_eq_of_zero_germ`
- `residualForce_eq_of_notMem_timeSupport`
- `tsupport_residualForce_sub_subset`
- `hasCompactSupport_residualForce_sub`
- `residualForce_eq_off_time_interval`
- `residualForce_positive_time_support`

The direct import `MethbokeAddon.FDSN.ResidualForce` is already present at the same exact revision.

## Current direct-copy chain

```text
ResidualForce          !=!
ResidualLocality       !=!  ← new
ResidualAdmission      next
JointResidual          pending
LocalizedResidual      pending
FamilyRealization      !=!
Main                   !=!
```

This is not yet a statically closed root: `ResidualForce` still has its own exact-revision dependency frontier. The next cut is `ResidualAdmission`, followed by `JointResidual` and `LocalizedResidual`.

[Machine-readable cutout receipt](FDSN_NATIVE_GAUGE_CUTOUTS.json) · [Native endpoint register](../endpoints/FDSN_NATIVE_GAUGE.md) · [Current extraction status](CURRENT_EXTRACTION.md)
