# Standalone ERC for RHRedPrimeRoot.radialRH

The complete export fell from **95,041,535** to **92,527,167** records, a reduction of **2,514,368 (2.6455%)**. Both builds export the closed theorem `RHRedPrimeRoot.radialRH : RiemannHypothesis` from `RHRedPrimeRoot.main`.

| Source | Native build | Worker | ERC |
|---|---|---|---:|
| [d2d9a368ff](https://github.com/randogelist/attack-on-stokes/tree/d2d9a368ffe31b32074be5444f51af955c83cbe0/rh-red/prime-root) | [50664803990](https://github.com/randogelist/test/actions/runs/50664803990) | `leaner-e-01` | 95,041,535 |
| [7dfc10426e](https://github.com/randogelist/attack-on-stokes/tree/7dfc10426ec9db89b991e7f111ed323c735aa4dc/rh-red/prime-root) | [50670780277](https://github.com/randogelist/test/actions/runs/50670780277) | `leaner-e-03` | 92,527,167 |

The comparison includes all changes between the two revisions. The later `directRH` control already uses the revised predecessor estimate.

## What changed

- [Counting](https://github.com/randogelist/attack-on-stokes/blob/7dfc10426ec9db89b991e7f111ed323c735aa4dc/rh-red/prime-root/RHRedPrimeRoot/Spine/Counting.lean) splits the Chebyshev sum at $y^{15/16}$ to bound the number of possible predecessors.
- [The six lemma replacements](https://github.com/randogelist/attack-on-stokes/blob/7dfc10426ec9db89b991e7f111ed323c735aa4dc/rh-red/prime-root/RHRedPrimeRoot/main.lean) cover the strip bound, sine bound, equivariant maps, line stabilizer index, grid interlacing and factorial estimate. The line argument uses transitivity of the general linear group, and the grid argument bounds a difference of clipped counts.
- [The packer](https://github.com/randogelist/attack-on-stokes/blob/7dfc10426ec9db89b991e7f111ed323c735aa4dc/rh-red/prime-root/PrimeRootPacking.lean) embeds proofs used within one group, reuses earlier proofs with matching types and universe parameters, and shortens equality chains. It tries bounded beta and zeta reduction before embedding dependencies, keeping the alternative only when it has fewer distinct local expression nodes. Lean checks the rebuilt declarations.

## Record counts

| Record class | Original | Reduced | Saved |
|---|---:|---:|---:|
| `def` | 36,353 | 36,304 | 49 |
| `expr` | 93,466,317 | 91,007,043 | 2,459,274 |
| `inductive` | 2,388 | 2,386 | 2 |
| `level` | 13,563 | 13,540 | 23 |
| `name` | 1,358,078 | 1,309,321 | 48,757 |
| `thm` | 164,748 | 158,485 | 6,263 |
| Unchanged classes | 88 | 88 | 0 |
| **Total** | 95,041,535 | 92,527,167 | 2,514,368 |

## Checks and scope

The two builds in the table used `+RHRedPrimeRoot:leanArts` in `rh-red/prime-root`. Both runs used Lean 4.33.0 and the same LeanExport 3.1.0 binary. Each export selected a single root with `leanexport RHRedPrimeRoot.main -- RHRedPrimeRoot.radialRH`. ERC counts every uncompressed JSON record once, including the metadata header. A line count and a traversal of the record tags and indices agreed on each stream. The reduced export had 5,039,442,798 uncompressed bytes.

A separate [Leaner 1 build](https://github.com/randogelist/test/actions/runs/50670907227) at `7dfc10426e` passed `+RHRedPrimeRoot.main:leanArts` on attempt 1. Its export also contained **92,527,167 records**. A byte comparison with `cmp` confirmed that the two compressed archives for this revision were identical. The Leaner 1 dependency check found all nine [equality fusion lemmas](PrimeRootPacking/Fusion.lean) and `RHRedPrimeRoot.predecessor_budget` reachable from `radialRH`.

All three exports and the Lean axiom reports give exactly `propext`, `Classical.choice` and `Quot.sound`. The reduced export retains `fixed_log_root_window`, `uniform_prime_root_window`, `prime_window` and `PrimeSeedAdmissibility.IsPrimeRoot`. Its dependency graph accounts for every record and excludes the six original lemmas, `RHRedPrimeRoot.directRH`, `RHRedWeakPNT.radialRH`, `riemannHypothesis`, `New.grh` and `sorryAx`.

These results apply to the linked builds. Independent kernel replay and final certification are outside this measurement.
