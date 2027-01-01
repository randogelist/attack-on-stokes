# FrozenReduction r6 on Lean 4.33.0

## Native targets

| Package relative to this directory | Target | What it checks |
| --- | --- | --- |
| `Prefix433` | `+CollatzDeltaOne.FrozenReduction.NativePrefix:leanArts` | The exact count definitions, r4 bound on fixed progressions and the implications from an explicit numerical count |
| `.` | `+CollatzDeltaOne.FrozenReduction.main:leanArts` | The full frozen inequality, the stronger floor on progressions, all positive cutoffs and the finite witness |

The prefix uses only the pinned interval statement and project imports. It
does not generate numerical tables. The ordinary count and the progression
counts have the same limit. The prefix uses the project-only r4 bound for
this unconditional conclusion. Its transfer at the larger frozen threshold
requires an explicit count hypothesis.

## Numerical proof

The full build obtains the unrounded estimate directly from Rahil Banthia's
[CollatzInterval.density](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/D37DeltaIceHarvestDensity.lean).
The definition in [D37Statement](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/D37Statement.lean)
counts odd starts strictly between N/3 and N with two first-hit deadlines.
Forgetting both deadlines gives a subset of the successful starts.
Two finite inductions yield 3(n+1) ≤ 2^38053 count(n) for every n ≥ 1.
The project limit then gives the larger floor 3/2^38053.

`Spine.Transfer` proves these implications. `Spine.Discharged` supplies the
numerical proof independently of the progression modules. The main entry
retains the r1 statement. It also exposes the lower bound on every fixed
progression and the witness at the original symbolic scale.

## Source and build notes

The full lock keeps the five Git revisions from r5. Both packages use
[BitwiseProofs433](../../CollatzDeltaOneBitwiseVisits/Proofs433), including
its guarded Lean 4.33 changes to private source copies. See the
[adapter notes](../../CollatzDeltaOneBitwiseVisits/README.txt) and
[interval credits](../../CollatzDeltaOneBitwiseVisits/THIRD_PARTY/Interval433-NOTICE.txt).
The source-only lock entries are required by the adapter. Regenerating the
lock would remove them. Build from the indicated package on the assigned
native worker. The full proof needs the upstream tables and a compatible
native build of all imported modules.

The progression modules use the Lean 4.33 conditional lemmas from the
[BitwiseVisits r4 changes](https://github.com/randogelist/attack-on-stokes/commit/ee78a82e16a956a3ac4d1fd6375a3d11375595c9).
See the [original credit](../../CollatzDeltaOneBitwiseVisits/THIRD_PARTY/BitwiseAP.txt),
[license](../../CollatzDeltaOneBitwiseVisits/THIRD_PARTY/LICENSE.txt)
and [notice](../../CollatzDeltaOneBitwiseVisits/THIRD_PARTY/NOTICE.txt).

## Evidence at preparation

The [independent r4 native check](https://github.com/randogelist/test/actions/runs/53102997674/job/164440019587)
finished with exit 0. Its bound is weaker than the frozen threshold.
The [r5 full job](https://github.com/randogelist/test/actions/runs/53103262297/job/164440814635)
was cancelled. Neither result verifies r6.
