#!/bin/bash
# Count four disjoint groups of the prepared gzip members in parallel.
# Each part covers a contiguous range in a single export, with no new header.
set -euo pipefail
export LC_ALL=C
shopt -s nullglob
parts=("$1"/part-*.gz)
(("${#parts[@]}" > 0)) || { echo "No compressed export parts" >&2; exit 1; }
for i in "${!parts[@]}"; do
  printf -v expected 'part-%06d.gz' "$i"
  [[ "${parts[i]##*/}" == "$expected" ]] || { echo "Missing part $i" >&2; exit 1; }
done
d=$(mktemp -d)
trap 'rm -f -- "$d"/chunk-{0,1,2,3}; rmdir -- "$d"' EXIT
pids=()
for ((worker=0; worker<4; worker++)); do
  (
    batch=()
    for ((i=worker; i<${#parts[@]}; i+=4)); do batch+=("${parts[i]}"); done
    if ((${#batch[@]})); then
      gzip -dc -- "${batch[@]}" | wc -lc
    else
      echo '0 0'
    fi
  ) >"$d/chunk-$worker" &
  pids+=("$!")
done
bad=0
for pid in "${pids[@]}"; do wait "$pid" || bad=1; done
((bad == 0)) || { echo "Decompression or wc failed" >&2; exit 1; }
sizes=$(awk '{n+=$1; b+=$2} END {printf "%.0f %.0f",n,b}' "$d"/chunk-*)
compressed=$(stat -c %s -- "${parts[@]}" | awk '{n+=$1} END {printf "%.0f",n}')
printf '%s %s %s\n' "$sizes" "$compressed" "${#parts[@]}"
