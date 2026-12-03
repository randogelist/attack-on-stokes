# AHVRPNT release checks

The native Lake workspace exposes the 36 named endpoints in AHVRPNT release v12 as independent build targets. A01 checks the headline `AHVR.zeroCountingMeasure_from_primePowers`. A02 checks the moments endpoint. Each selector imports its original owner module and runs `#check` on the fully qualified declaration. The [release index](endpoints.json) lists A01–A36 in the upstream manifest's order.

| Target | Contents |
| --- | --- |
| `+AHVRPNTChecks.A01` to `+AHVRPNTChecks.A36` | One selected declaration with its required imports |
| `AHVRPNTChecks` (default) | All 36 wrappers through a single aggregate |

## Replay the reduction history

Local commit `295cd78b24719788f931f24051a366d74d5026d5` preserves the 38 original reduction commits, the release baseline, the audit scripts and the recorded builds. From the repository root, create a detached checkout at a fresh path and verify that both historical patches reproduce the reduced source tree.

```sh
git worktree add --detach ../attack-on-stokes-ahvrpnt-audit 295cd78b24719788f931f24051a366d74d5026d5
(cd ../attack-on-stokes-ahvrpnt-audit && ./verify-archive-apply)
```

This check uses Git and Python. The audit checkout's `README.md` lists the pinned compiler, dependency cache and original native build artifacts used for Lean replays. The original build receipts can also be inspected directly, for example with `git show 295cd78:final-capsule-validation.log`.

## Sources and package options

The source directories in the native configurations point directly to the tracked cutouts. The five packages correspond to AHVRPNT v12, AHVR v6, compact GRH, HVR Three and HVR Resolvent. The configurations relocate source directories and path dependencies. They preserve the source packages’ Lean options, including the stricter `Development` library profile and compact GRH's package-wide settings. The HVRThree target declares its 18 staged modules. The upstream HVRThree roots `HVRThreeEquivalences` and `HVRThreeFromCompact`, and the GRH `Challenge` library, fall outside the release closure and are omitted. The five locks retain their exact external Git revisions. The toolchain is Lean 4.33.0 and the Mathlib revision is `db584cd6d46c92f209a44c0f1c829460d327499d`.

All checks share the same package build outputs. The AHVRPNT release source includes its donor modules in the effective form specified by the upstream installation recipe. The unqualified `Main` resolves through compact GRH in this workspace.

## Prepare a workspace

From a checkout, Python and Git can stage the native configuration and committed sources at an exact **consumer** commit. The input commit must contain this package and its Batch 72 source register. The materializer checks the inherited and additional source paths against the registered Git blob identities, including the release-edited donor. The output must be a fresh directory. On an authorized build host, append `--packages /path/to/admitted/.lake/packages` to bind its existing dependency checkout and compiled Mathlib. Source staging works without that argument.

```sh
python3 LeanCutout/CompilePackets/AHVRPNT/materialize.py --checkout . --commit "$(git rev-parse HEAD)" --output /tmp/ahvrpnt-source
```

Pass `--reduced` to apply the Leaner source and Lake configuration changes after the materializer verifies and exports the pinned release. The reduced A01 selector reaches 59 local project sources. It exposes the same 36 release declarations and the PriorityBase check. Both editions use the same pinned external dependencies. For the complete reduced package, run `lake build +AHVRPNTChecks +AHVRPNTChecks.PriorityBase` in the exported package directory.

On an **authorized build host** using the pinned toolchain and dependency cache, enter the staged `LeanCutout/CompilePackets/AHVRPNT` directory. One or several selectors can share the same Lake invocation. For example, `lake build +AHVRPNTChecks.A01 +AHVRPNTChecks.A02` requests two selectors. `lake build AHVRPNTChecks` requests the complete release. Build dispatch and receipts are governed by the [project CI policy](../../../ci/README.md).

The package and selectors received static source and configuration checks. Lean compilation at this consumer revision and theorem-level audits have separate evidence requirements.

## Replay the Leaner reductions

The reduced edition incorporates the Leaner project at commit `2174a7c0c4ade772339295ce0b792a1139e34386`. The [reduction evidence](reductions/evidence/README.md) records the source measurements and native checks.

From the repository root, export the reduced edition into a new directory, verify its inputs against the imported commit, and inspect its source dependencies. The inspection commands use the package's pinned Lean 4.33.0 executable on `PATH` or the path passed with `--lean`.

```sh
packet=LeanCutout/CompilePackets/AHVRPNT
python3 "$packet/materialize.py" --checkout . --commit "$(git rev-parse HEAD)" --reduced --output /tmp/ahvrpnt-reduced-export
python3 "$packet/reductions/verify_export.py" /tmp/ahvrpnt-reduced-export
python3 "$packet/reductions/tools/inspect_sources.py" /tmp/ahvrpnt-reduced-export
python3 "$packet/reductions/tools/inspect_sources.py" /tmp/ahvrpnt-reduced-export --affected AHVRPrimeWindowCount
```

A reduced export with the pinned package cache also includes the standalone replay tools. From the export root, use Python 3.11 or newer and the pinned Lean and Lake executables. Set `AHVRPNT_TOOLCHAIN_BIN` to their directory if needed. The last command exports the local sources for a warm target into a fresh directory for an independent build.

```sh
./build-local AHVRPNTChecks.A01
./check-affected --list AHVRPrimeWindowCount
./export-local ../ahvrpnt-a01-sources AHVRPNTChecks.A01
```

For the declaration audit, materialize both the original and the reduced edition with `--packages` pointing to the pinned dependency cache. Build `+AHVRPNTChecks` and `+AHVRPNTChecks.PriorityBase` in each exported packet directory. Then run the following command from the repository root with the two export roots. It checks the types and axiom sets of the 36 release declarations and the PriorityBase theorem against the original build.

```sh
python3 "$packet/reductions/tools/audit_endpoints.py" /tmp/ahvrpnt-original-export /tmp/ahvrpnt-reduced-export
```

For the broader library checks, use builds that contain the full compact GRH `Main` module and all 173 original noncompact modules on both sides. Some of these modules sit outside the reduced release target. Pass `--list-targets` to the audit command to print the Lake build targets for both exports. The noncompact check compares public declaration types, definition bodies and axioms. The compact check compares axiom sets using the recorded matcher renames.

```sh
python3 "$packet/reductions/tools/audit_library.py" /tmp/ahvrpnt-original-export /tmp/ahvrpnt-reduced-export --scope noncompact
python3 "$packet/reductions/tools/audit_library.py" /tmp/ahvrpnt-original-export /tmp/ahvrpnt-reduced-export --scope compact
```

To compare compact GRH declaration types as well as axioms, run the archived declaration check against the two built exports. It aligns the generated matcher names and checks the five compact endpoints.

```sh
python3 "$packet/reductions/tools/audit_compact_types.py" /tmp/ahvrpnt-original-export /tmp/ahvrpnt-reduced-export
```

[Upstream release manifest](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/manifest.json) · [AHVR dependency register](../../ImportClosure69/AHVR.json)
