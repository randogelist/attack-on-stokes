# Parallel bridge workflow

The active plan schedules 69 jobs in 15 stages. It combines the 48 existing construction targets with 21 dimensional subbridges and has 100 direct prerequisite links. Seven of the subbridges are auxiliary constructive routes. The runner reads the [original theorem contracts](../endpoints/BRIDGE_IMPORT_DERIVATIONS.json) together with the [effective subbridges and prerequisites](../endpoints/DIMENSIONAL_BRIDGE_GRAPH.json). Each stage contains a plan and one plain-text assignment per job. [Mathematical rationale and source evidence](../endpoints/DIMENSIONAL_BRIDGE_GRAPH.md)

Each packet includes its [B-Tier subspine](../endpoints/subspines/README.md). The numbered statements give the argument, direct local dependencies and the scope of the conclusion. Packet preparation reads the project-authored derivation even when no text worker is selected. The source and compiler checks retain their own evidence fields.

Each assignment includes the local Lean bindings, a deduction for each numbered step, the target identity and the precise closure claim. The runner reads the registered declarations from the checkout. A missing required cutout or a declaration mismatch fails that assignment. Packet selectors link to an existing check where the path, line and name match. [Local endpoint register](../endpoints/SUBSPINE_CUTOUT_ENDPOINTS.md)

When adding or removing entries, update the totals in the [register](../endpoints/SUBSPINE_CUTOUT_ENDPOINTS.json). After editing it, run `python3 parallel-bridge-workflow/cutout_endpoints.py --write` to refresh the dossier sections and the reverse index. Run the same command without `--write` to check that both agree with the register. To check source lines and prepare a single chain, run `python3 parallel-bridge-workflow/run.py --bridge CH01`.

For project CI, use a checkout in WSL-Leaner on E:. The Python job count controls parallel work inside that checkout. GitHub Actions runner slots are scheduled separately. [WSL-Leaner CI and routing](../ci/README.md)

## Run from the repository root

```sh
python parallel-bridge-workflow/run.py --jobs 16
```

On Windows, use `py -3` as the launcher if preferred. On Debian or WSL use `python3` if that is the installed command. The runner reads the source files in the local checkout, checks each named declaration at its registered line, and prepares one work packet per job. It completes each stage before opening the next. Stage 1 has 13 independent assignments, and stage 2 has 12. The configured worker count limits how many run simultaneously.

| What to run | Arguments to `run.py` |
|---|---|
| Inspect the schedule without producing packets | `--list` |
| Run one stage | `--stage 2 --jobs 16` |
| Prepare one bridge | `--bridge CH01` |
| Put results in another directory | `--out PATH` |
| Use an existing pinned Mathlib source checkout | `--mathlib-src PATH` |

A selected stage or bridge can run independently. Its packet names each required earlier bridge and records whether the earlier packet is available. To reproduce the complete sequence, run all stages into the same output directory.

## Preparing a bridge for Lean

The [Lean bridge endpoints](../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/README.md) provide the optional `BridgeEndpoints` target and a native retraction adapter.

Run `python3 parallel-bridge-workflow/run.py --bridge M4.3` from the repository root. Read `workspace/stage_6/M4.3/packet.json` under `parallel-bridge-workflow/`, or open the [formalization plan in the dossier](../endpoints/subspines/M4.3.md#lean-formalization-plan).

| Formalization task | Packet fields |
| --- | --- |
| Open the Lean source | `lean_handoff.proposed_module`, `proposed_namespace` and `proposed_endpoint`. The field `lean_handoff.source_file` gives the repository path. [M4.3 source](../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/M4_3.lean) |
| State the hypotheses and result | `hypotheses` and `registered_output` give the bridge contract. Read `cutout_endpoint_chain.paper_status`, `closure`, and `remaining` before choosing the strength of the Lean statement. |
| Formalize one numbered step | Each `lean_handoff.steps` entry gives the name of its proposition definition, its mathematical statement, earlier step IDs and cutout aliases. Each alias resolves in `lean_handoff.inputs` to a source file, line, declaration and the specific fact it provides at `cutout_source_revision`. A qualified name or packet selector is included where registered. |
| Assemble the endpoint | Prove the step propositions for a calibrated context, then prove its `conclusion`. Check the bridge-level inputs in `prerequisite_packets` and the target identity in `cutout_endpoint_chain.identity`. Resolve source references to actual imports in the selected pinned package. |

For example, M4.3's `step2` takes the uniform inverse bound on a bounded layer and deduces that witnesses for convergent data are Cauchy. It cites no earlier local lemma. Its `step3` explicitly uses `step2` and cites a periodic three-dimensional smoothness result. The bridge still needs the native inverse bound and physical readout at the claimed scope. The packet records compiler evidence separately in `verification`.

## Assign the mathematical work

**For a person**, open the stage's `PLAN.txt`, assign one bridge file to each worker, and record the result in that bridge's `notes.md`. Each brief gives the mathematical target, its hypotheses, the B-Tier argument, declaration references, and the outstanding native obligation. If a predecessor established only a conditional statement, carry its hypotheses into the next job.

**For a local text worker**, append `--worker EXECUTABLE [ARG ...]` as the last option. Choose a local program that takes a UTF-8 job on standard input and writes its mathematical response to standard output. Use an absolute path for a worker script or its configuration. The runner invokes the program directly with the bridge's output directory as its working directory. It supplies the assignment, preparation packet and available prerequisite handoffs. Worker concurrency follows the same stage schedule. A successful response is written to `worker.md` and can be consumed by later stages.

The default command performs the static preparation itself. The assigned person or selected text worker can use the authored subspine as the starting point for further proof work. Local work covers source inspection, B-Tier reasoning and candidate preparation. The bridge runner performs static preparation. Project Lean compilation and kernel audits on E: remain pending execution authorization. [Runner and cache policy](../ci/README.md)

## Stage directory

| Stage | Parallel jobs | Assignments |
| ---: | ---: | --- |
| [1](stage_1/PLAN.txt) | 13 | M5.1, M6.4, M9.1, M11.1, WR05C-L1, CH01-DATA, M9.4T, M9.4R, FDSN-PRODUCT, D1-TRANSFER, D2-TORUS, D3-QFB, D4-WIENER |
| [2](stage_2/PLAN.txt) | 12 | M6.5, M9.2, M9.3, M9.4, M9.5, M9.6, M9.8, M11.2, WR05C-L5-TRACE, WR05C-L2T, WR05C-L2R, D2-EUCLID |
| [3](stage_3/PLAN.txt) | 4 | M6.6, M9.7, M4.1T, M4.1R |
| [4](stage_4/PLAN.txt) | 5 | M4.1, M4.2T, M4.5T, M4.2R, M4.5R |
| [5](stage_5/PLAN.txt) | 4 | M4.2, M4.5, CH01, D4-WIENER-READOUT |
| [6](stage_6/PLAN.txt) | 3 | M4.3, M6.1, M10.1 |
| [7](stage_7/PLAN.txt) | 7 | M4.4, M3.1, M6.7, DU01, M10.2, M10.3, M10.6 |
| [8](stage_8/PLAN.txt) | 6 | M3.2, M1.1, M6.3, EH03, M10.4, D4-CRITICAL |
| [9](stage_9/PLAN.txt) | 4 | M1.2, DU03, M10.5, M11.3 |
| [10](stage_10/PLAN.txt) | 1 | M2.1 |
| [11](stage_11/PLAN.txt) | 2 | M2.2, M5.2 |
| [12](stage_12/PLAN.txt) | 4 | M2.3, M5.3, M6.2, EH01 |
| [13](stage_13/PLAN.txt) | 2 | DU02, EH02 |
| [14](stage_14/PLAN.txt) | 1 | EH04 |
| [15](stage_15/PLAN.txt) | 1 | EH05 |

M4.1 starts with the shared Fourier scale. Its periodic and Euclidean realizations occupy separate jobs. CH01 consumes the periodic realizations and its three-dimensional SmallH12 source packet. The all-dimensional Wiener readout uses the same periodic graph tools with a different ordinary solution and source threshold. [Dependency map](../endpoints/DIMENSIONAL_BRIDGE_GRAPH.md)

## Outputs and source scope

The default output is `parallel-bridge-workflow/workspace/stage_N/<ID>/`. The stage summary records the selected jobs. The per-job files have distinct owners. When a canonical job moves, its first preparation copies any handwritten notes from the recorded previous stage. Existing notes at the new location take precedence. Worker results are evaluated against the current assignment and prerequisites. When a selected text worker uses a cached prerequisite result, the runner rechecks its required cutout declarations before passing the text downstream. A packet-only run reads the selected jobs’ sources.

| File | Contents | On a rerun |
|---|---|---|
| `packet.json` and `packet.md` | Target, B-Tier derivation, prerequisite links and source readback | Regenerated |
| `notes.md` | Human-authored derivation and remaining obligations | Preserved |
| `worker.md` | Output of an explicitly selected text worker | Replaced after a successful worker response |
| `status.json` | Whether the saved worker response is valid for a subsequent handoff | Updated for the selected job |

After an error the runner reports the affected bridge and returns a nonzero exit code. Independent jobs continue. Dependent text workers wait for the failed prerequisite to be repaired. The previous answer and human notes stay on disk; the status record controls which worker answer is passed downstream.

The runner reads direct copies and initialized submodule paths at their registered locations. Mathlib defaults to `.lake/packages/mathlib`. Use `--mathlib-src` to point to a source checkout containing `Mathlib/` at the [referenced Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d). If a required local cutout is absent, its packet records `missing_cutout` and the run exits with an error. An absent optional source is recorded as `unavailable` with its pinned link. A present source with a different declaration at the registered line produces a mismatch and a nonzero exit. Repeated references share one file read within a run.

The periodic FDSN closure and the optional NavierStokesAndEuler seeds retain their separate source foundations. The seed snapshots use Lean 4.34.0-rc2 and a different Mathlib revision from the consumer's Lean 4.33.0 foundation. A local declaration match establishes source availability at that line. A native proof closure requires separate evidence for the exact target. [Source inventory](../LeanCutout/CURRENT_EXTRACTION.json) · [Verification record](../docs/FORMALIZATION.md)

## Major-Major frontier

The [seven-endpoint spine](../B-Tier-Major-Major/README.md#parallel-work) has a separate [dependency graph](../endpoints/MAJOR_MAJOR_SPINE.json). After E0, the GGH window branch and the action branch can proceed in parallel. This plan adds no jobs to the schedule above.
