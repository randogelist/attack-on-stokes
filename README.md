# Leaner AHVRPNT reduction archive

This checkout contains the 38 development commits ending at `2174a7c`, their reduced Lean sources, audit tools, measurements, and replay logs. The archive commit's first parent is the original branch tip. Its second parent retains the release source tree named in `release-base.tree`. Both parents travel with a full clone of the published history.

## Check the source

From the archive checkout, run `./verify-archive-apply`. It applies each patch to its recorded Git tree in a temporary index and compares the resulting `LeanCutout` tree with this commit. This check needs Git and Python. To review the individual development commits, run `git log --oneline 2174a7c`.

## Replay Lean on the original foundation

Use the native compiler and package cache listed in the [reduction guide](VERIFY-REDUCTIONS.md). In a fresh archive checkout on Leaner with access to the retained workspace, bind the pinned external packages before building:

```sh
packet=LeanCutout/CompilePackets/AHVRPNT
mkdir -p "$packet/.lake"
ln -s "$(realpath "/var/tmp/ahvrpnt-reduced/$packet/.lake/packages")" "$packet/.lake/packages"
./build-local AHVRPNTChecks.A01
./build-local --no-build AHVRPNTChecks.A01
```

Lake writes build artifacts in this checkout. `refresh-owners` updates the tracked endpoint register. Run edits and rebuild experiments in a separate worktree.

The historical type and axiom comparisons also read native artifacts and `full-package.log` in `/var/tmp/priority-base-native-4a8238d/07-AHVRPNT-Assembly`. The [compact GRH audit](compact-audit/COMPACT-AUDIT.md) used the original and trial builds in that lane and `/var/tmp/ahvr-tree-compact-reduction`. Its scripts retain those absolute paths. Running its verifier there rewrites the three comparison logs. The archive includes the scripts, generated Lean checks, comparison tables and receipts. The toolchain, shared dependency cache and compiled binaries reside on Leaner.

The log collection includes failed, successful and partial experiments. The successful clean A01 replay is `final-a01-clean-replay.log`. The release and PriorityBase replay is `final-release-source.log`. The recorded build-event inventory is `goal-rebuilds.tsv`; the original log timestamps used by `summarize-rebuilds` are in `receipt-mtimes.tsv`. Git gives files new timestamps on checkout.
