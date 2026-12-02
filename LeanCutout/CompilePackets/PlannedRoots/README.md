# Planned root checks

Six qualified declaration checks use the source paths and ordered imports recorded in the [Batch 69 graphs](../../ImportClosure69/). The [endpoint register](endpoints.json) identifies the defining module, source line and wrapper for each selector.

| Context | Checks | Source modules in joint stage | Foundation |
|---|---|---:|---|
| Emperor | PR01 | 68 | Lean 4.33.0 |
| FDSNR3 | PR02 | 259 | Lean 4.33.0 |
| OpenAI | PR03, PR04 | 601 | Lean 4.34.0-rc2 |
| HistoricalMethboke | PR05, PR06 | 193 | Lean 4.33.0 |

From the repository root, the following commands list the declarations, show their pinned source bindings, and stage one workspace with both optional OpenAI checks.

```sh
python3 LeanCutout/CompilePackets/PlannedRoots/packet.py list
python3 LeanCutout/CompilePackets/PlannedRoots/packet.py plan PR03 PR04
python3 LeanCutout/CompilePackets/PlannedRoots/packet.py stage OpenAI /tmp/planned-openai
```

Staging requires a new destination directory. Each logical module links to one tracked source. The generated Lake package uses the original dependency lock, including Comparator for OpenAI. Each wrapper imports its owner and issues one qualified `#check`. The selection file records the module name for a build of that selector on the native WSL-Leaner E: runner.

The Emperor check uses the Modified NSE v2 archive and the v5 material base selected by its launcher. The archived `SingularClosure.PeriodicPoincare` supplies the base variant. Seventeen overlay modules receive the v2 weak linter arguments and 51 base modules receive the v5 material linter options. The native workspace stages those sources and options for a fresh build. The other Methboke contexts keep their original Git revisions, and the historical small-data check uses the selected 572fd9e sources.

The packets have been checked for source identity, ordered imports and staging. Compilation and proof verification each require a matching receipt from an authorized run. Route new runs through the private `randogelist/test` repository. [Project CI routing](../../../ci/README.md)
