# Parallel bridge workflow

Run the 48 bridge assignments from a full local checkout of `attack-on-stokes` using Python 3.8 or later. The runner reads the bridge register from the adjacent `endpoints/` directory. Each `stage_N` contains a `PLAN.txt` and one plain-text assignment per bridge. The plan follows the [bridge derivations](../endpoints/BRIDGE_IMPORT_DERIVATIONS.md) and their 73 direct prerequisite links. Of the 48 jobs, 45 are required and three belong to the optional M11 threshold comparison.

For project CI, use a checkout in WSL-Leaner on E:. The Python job count controls parallel work inside that checkout. GitHub Actions runner slots are scheduled separately. [WSL-Leaner CI and routing](../ci/README.md)

## Run from the repository root

```sh
python parallel-bridge-workflow/run.py --jobs 16
```

On Windows, use `py -3` as the launcher if preferred. On Debian or WSL use `python3` if that is the installed command. The runner reads the source files in the local checkout, checks each named declaration at its registered line, and prepares one work packet per job. It completes each stage before opening the next. Six jobs can run together in stage 1 and ten in stage 2, the widest stage. The concurrency setting is a ceiling.

| What to run | Arguments to `run.py` |
|---|---|
| Inspect the schedule without producing packets | `--list` |
| Run one stage | `--stage 2 --jobs 16` |
| Prepare one bridge | `--bridge CH01` |
| Put results in another directory | `--out PATH` |
| Use an existing pinned Mathlib source checkout | `--mathlib-src PATH` |

A selected stage or bridge can run independently. Its packet names each required earlier bridge and records whether the earlier packet is available. To reproduce the complete sequence, run all stages into the same output directory.

## Assign the mathematical work

**For a person**, open the stage's `PLAN.txt`, assign one bridge file to each worker, and record the result in that bridge's `notes.md`. Each brief gives the mathematical target, its hypotheses, the B-Tier argument, declaration references, and the outstanding native obligation. If a predecessor established only a conditional statement, carry its hypotheses into the next job.

**For a local text worker**, append `--worker EXECUTABLE [ARG ...]` as the last option. Choose a local program that takes a UTF-8 job on standard input and writes its mathematical response to standard output. Use an absolute path for a worker script or its configuration. The runner invokes the program directly with the bridge's output directory as its working directory. It supplies the assignment, preparation packet and available prerequisite handoffs. Worker concurrency follows the same stage schedule. A successful response is written to `worker.md` and can be consumed by later stages.

The default command performs the static preparation itself. An authored derivation comes from the assigned person or the selected text worker. Local work covers source inspection, B-Tier reasoning and candidate preparation. The bridge runner performs static preparation. Project Lean compilation and kernel audits on E: remain pending execution authorization. [Runner and cache policy](../ci/README.md)

## Stage directory

| Stage | Parallel jobs | Work |
|---:|---:|---|
| [1](stage_1/PLAN.txt) | 6 | Native Stokes coordinates, smooth Lie core, radial topology, forced residual and seed contracts, optional finite root |
| [2](stage_2/PLAN.txt) | 10 | Duhamel response, smooth reference density, Borel endpoints, forced actions and dimension transfers, optional threshold limit |
| [3](stage_3/PLAN.txt) | 5 | Bounded-layer closure, density, section nullity, forced energy balance, periodic small-data characterisation CH01 |
| [4](stage_4/PLAN.txt) | 7 | Physical graph readout, horizon adapters, norm escape, first missing datum, forced continuation and budgets |
| [5](stage_5/PLAN.txt) | 5 | Readout on admitted smooth data, horizon compatibility, density of admitted data, Ehrenfest escape, terminal trace |
| [6](stage_6/PLAN.txt) | 4 | Representation surjection, global branch assembly, common forced tails, optional threshold comparison |
| [7](stage_7/PLAN.txt) | 1 | Smooth quotient readout |
| [8](stage_8/PLAN.txt) | 2 | Readout fidelity and smooth solution charts |
| [9](stage_9/PLAN.txt) | 4 | Admitted injectivity, tangent Lie structure, tangent density and the Ehrenfest generator |
| [10](stage_10/PLAN.txt) | 2 | Constructive–obstructive duality and the expectation identity |
| [11](stage_11/PLAN.txt) | 1 | Infinite flux at an accessible endpoint |
| [12](stage_12/PLAN.txt) | 1 | Conditional Ehrenfest/Osgood coverage equivalence |

M4.1 is the native priority. Its periodic instance feeds M4.2 and M4.5, which together supply the prerequisites for CH01. Stage 2 can expose the outstanding pure Euclidean lift in M9.8 while unrelated bridges proceed. Stage 12 hands off the still-open alternatives M7 and M8: proving the independent AB63 estimate or exhibiting an actual accessible endpoint requires further mathematics.

## Outputs and source scope

The default output is `parallel-bridge-workflow/workspace/stage_N/<ID>/`. The stage summary records the selected jobs. The per-job files have distinct owners.

| File | Contents | On a rerun |
|---|---|---|
| `packet.json` and `packet.md` | Target, argument, prerequisite links and source readback | Regenerated |
| `notes.md` | Human-authored derivation and remaining obligations | Preserved |
| `worker.md` | Output of an explicitly selected text worker | Replaced after a successful worker response |
| `status.json` | Whether the saved worker response is valid for a subsequent handoff | Updated for the selected job |

After an error the runner reports the affected bridge and returns a nonzero exit code. Independent jobs continue. Dependent text workers wait for the failed prerequisite to be repaired. The previous answer and human notes stay on disk; the status record controls which worker answer is passed downstream.

The runner reads direct copies and initialized submodule paths at their registered locations. Mathlib defaults to `.lake/packages/mathlib`. Use `--mathlib-src` to point to a source checkout containing `Mathlib/` at the [referenced Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d). An absent source is recorded as `unavailable` with its pinned link. A present source with a different declaration at the registered line produces a mismatch and a nonzero exit. Repeated references share one file read within a run.

The periodic FDSN closure and the optional NavierStokesAndEuler seeds retain their separate source foundations. The seed snapshots use Lean 4.34.0-rc2 and a different Mathlib revision from the consumer's Lean 4.33.0 foundation. A local declaration match establishes source availability at that line. A native proof closure requires separate evidence for the exact target. [Source inventory](../LeanCutout/CURRENT_EXTRACTION.json) · [Verification record](../docs/FORMALIZATION.md)
