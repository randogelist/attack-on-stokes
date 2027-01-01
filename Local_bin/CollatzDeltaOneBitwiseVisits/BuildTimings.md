# BitwiseVisits build timings on Leaner-01

## Scope

The measured target is `+CollatzDeltaOne.BitwiseVisits.Transfer:leanArts`
in `Local_bin/CollatzDeltaOneBitwiseVisits/Native433` under Lean 4.33.0.
The experiment rebuilds all 19 BitwiseAP modules and all nine BitwiseVisits
modules in this target, including the final integration. The Mathlib and
prefix dependencies are warm. Transfer still takes the interval bound as
a hypothesis. These timings do not cover the separate interval proof,
the root main target, runner setup or queueing.

## Variants

- A starts from `307e6322a53ed04726a81694b99de39212d40591` and includes
  only the Clock fix in `87c538716a93f3895e488f3fd72fe4f2f39ba3dc`.
  Lean could not identify the two filters in the original proof by
  definitional equality. All three builds compare filter membership.
- B is `3451471f1aa2f9a4ccc9a1913295f74fd255f90d`. The two independent
  branches use narrower Mathlib imports. The AP branch loads the valuation
  dependency in Parameters. ShortPair adds two inequalities directly.
  Numbers shares positivity of the decimal denominator and compares
  numerators directly when the denominators coincide.
- C is `3e944555c1e6b4930937dab7d857130995837230`. The common gap bound moves to FairPair. Moments can then
  run independently of Curvature and Gap. FairTail imports the two
  branches. The moment proof squares the signed difference and cancels
  the two opposite linear terms. This avoids splitting the change in
  the absolute gap into four cases.

## Rebuilds

| Variant | Run 1 (s) | Run 2 (s) | Run 3 (s) | Median (s) |
|---|---:|---:|---:|---:|
| A, baseline | 54.572 | 56.421 | 51.625 | 54.572 |
| B, generation 1 | 26.715 | 25.888 | 27.282 | 26.715 |
| C, generation 2 | 20.391 | 21.495 | 21.286 | 21.286 |

The median wall time fell by **51.0%** from A to B and **20.3%** from B
to C. The net reduction from A to C was **61.0%** (33.286 seconds).
The relative reductions use the previous variant as the denominator.
Only these nine runs form the comparison. Earlier development runs and
a series interrupted for another measurement are excluded.

The order was A B C, B C A, C A B. One native E-backed Leaner-01 ran
each invocation sequentially with `LEAN_NUM_THREADS=16`. Each timed
run had its own empty `LAKE_CACHE_DIR` with `LAKE_ARTIFACT_CACHE=false`
and `LAKE_RESTORE_ARTIFACTS=true`. The clock covers the Lake process
from launch to exit, including dependency checks. Each log reports
the same 28 rebuilt modules and 8,782 total Lake jobs.

To reproduce, warm the pinned dependencies for each revision on a
dedicated worker. In each disposable Native433 build tree, set aside
the `BitwiseAP` and `CollatzDeltaOne/BitwiseVisits` subdirectories under
both `.lake/build/lib/lean` and `.lake/build/ir` before each timed run.
Keep all other build products in place and use the cache settings above.

```sh
lake --no-cache --offline build +CollatzDeltaOne.BitwiseVisits.Transfer:leanArts
```

## Cache replay

Prime the assigned worker's artifact cache for each variant with
`LAKE_ARTIFACT_CACHE=true` on a clean source tree. For each probe, start
from another fresh source tree with no `.lake` directories, keep
`LAKE_RESTORE_ARTIFACTS=true`, unset `LAKE_ARTIFACT_CACHE` and point
`LAKE_CACHE_DIR` to that same worker's cache. Time only the Lake command.
The replay order for each target set was A C C A A C. All probes require
a zero exit status and zero compiled modules.

```sh
lake --no-cache --offline --no-build build +BitwiseAP.Density.Dilation:leanArts +CollatzDeltaOne.BitwiseVisits.Spine.Core:leanArts
lake --no-cache --offline --no-build build +CollatzDeltaOne.BitwiseVisits.Transfer:leanArts
```

| Target set and variant | Lake jobs | Run 1 (s) | Run 2 (s) | Run 3 (s) | Median (s) |
|---|---:|---:|---:|---:|---:|
| Dilation + Core A | 8718 | 3.773 | 3.769 | 3.769 | 3.769 |
| Dilation + Core C | 1975 | 0.746 | 0.747 | 0.740 | 0.746 |
| Transfer A | 8782 | 3.670 | 3.784 | 3.774 | 3.774 |
| Transfer C | 8782 | 3.772 | 3.774 | 3.783 | 3.774 |

The branch replay median fell by 80.2% (3.769 s to 0.746 s).
The full replay median was unchanged at 3.774 s.

The first probe isolates the two branches. Transfer also includes the
unchanged prefix proof and its Mathlib imports. The cached CI request
replays Transfer only. Its title reports the local rebuild comparison.
