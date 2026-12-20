#!/usr/bin/env bash
# Standalone native Leaner export after a completed build. Never part of Lake or CI.
# The operator supplies the compiled package and dependency paths in LEAN_PATH.
set -euo pipefail
umask 077
ulimit -c 0
: "${LEAN_PATH:?Expected the checked native project library first, then its pinned dependencies}"
: "${RHRED_COMMIT:?Expected the source revision of those libraries}"
[[ $RHRED_COMMIT =~ ^[0-9a-f]{40}$ ]] || { echo "Invalid source revision" >&2; exit 1; }
grep -qi microsoft /proc/sys/kernel/osrelease || { echo "Requires native WSL2" >&2; exit 1; }
[[ ${WSL_DISTRO_NAME:-Leaner} == Leaner ]] || { echo "Requires Leaner" >&2; exit 1; }
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux
export PATH="$LEAN_SYSROOT/bin:$PATH"
export LEAN_ABORT_ON_PANIC=1
exporter="$HOME/.local/bin/leanexport-4.33.0"
reader="$(cd -- "$(dirname -- "$0")" && pwd -P)/../prime-root-disc/count-erc.pl"
module=RHRedDiscNext.All
project="${LEAN_PATH%%:*}"
[[ -x $exporter && -r $reader && -d $LEAN_SYSROOT ]] || { echo "Missing exporter, reader or sysroot" >&2; exit 1; }
[[ -s $project/RHRedDiscNext/All.olean ]] || { echo "Missing checked comparison module" >&2; exit 1; }
roots=(RHRed.RadialCheck.radialRH RHRedPrimeRootDisc.Compare.fixedWidthRH
       RHRedPrimeRootDisc.Compare.discRH RHRedPrimeRootDisc.Compare.ordinaryRH
       RHRedDiscNext.Radial.originalBaseRH RHRedDiscNext.arithmeticRH RHRedDiscNext.wholeRH)
labels=(A B C D E F G)
out=$(mktemp -d "$HOME/RHRED_DISC_ERC.XXXXXXXX")
trap 'echo "Export stopped. Diagnostics in $out" >&2' ERR
printf 'OUTPUT %s\nSOURCE %s\nMODULE %s\nEXPORTER %s\nLEAN_PATH %s\n' \
  "$out" "$RHRED_COMMIT" "$module" "$exporter" "$LEAN_PATH" | tee "$out/inputs.txt"
for i in "${!roots[@]}"; do
  dir="$out/${labels[i]}"
  mkdir "$dir"
  theorem=${roots[i]}
  printf '%s %s\n' "${labels[i]}" "$theorem" | tee -a "$out/inputs.txt"
  "$exporter" "$module" -- "$theorem" 2>"$dir/export.log" | gzip -1c >"$dir/partial.gz"
  gzip -dc "$dir/partial.gz" | perl "$reader" "$theorem" 2>"$dir/read.log" | tee "$dir/counts.txt"
  counts[i]=$(awk '$1 == "EXPORT_RECORDS" { print $2 }' "$dir/counts.txt")
  [[ ${counts[i]} =~ ^[1-9][0-9]*$ ]] || { echo "Invalid count in $dir" >&2; exit 1; }
  mv "$dir/partial.gz" "$dir/theorem.jsonl.gz"
  stat -c 'COMPRESSED_BYTES %s' "$dir/theorem.jsonl.gz" | tee -a "$dir/counts.txt"
done
{
  printf 'variant\tERC\tdelta_from_A\troot\n'
  for i in "${!roots[@]}"; do
    printf '%s\t%s\t%+d\t%s\n' "${labels[i]}" "${counts[i]}" "$((counts[i]-counts[0]))" "${roots[i]}"
  done
} | tee "$out/comparison.tsv"
{
  printf 'pair\tdelta_ERC\n'
  for pair in 2:1 2:3 4:2 5:4 6:4 6:5; do
    i=${pair%:*}
    j=${pair#*:}
    printf '%s-%s\t%+d\n' "${labels[i]}" "${labels[j]}" "$((counts[i]-counts[j]))"
  done
} | tee "$out/deltas.tsv"
echo "LEANEXPORT_ERC_COMPLETE $out/comparison.tsv $out/deltas.tsv"
