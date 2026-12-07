#!/bin/bash
set -euo pipefail
export LC_ALL=C
src="$(cd -- "$(dirname -- "$0")" && pwd)"
work="$(mktemp -d "$PWD/.c-preflight-e01.XXXXXXXX")"
trap 'rm -rf -- "$work"' EXIT
cd -- "$work"
printf 'C_PREFLIGHT_ONLY request=%s worker=%s\n' "${REQUEST_ID:-unbound}" "${RUNNER_NAME:-unbound}"
if [[ "${SLOT:-}" != 01 || "${RUNNER_NAME:-}" != Leaner ]]; then
  echo 'ERROR wrong worker binding'; exit 3
fi
for f in sieve.c prime_test.c; do
  [[ -s "$src/$f" ]] || { echo "ERROR missing $f"; exit 3; }
done
command -v cc >/dev/null || { echo 'ERROR cc unavailable'; exit 3; }
printf 'CPU: '; grep -m1 'model name' /proc/cpuinfo || true
printf 'Visible CPUs: '; getconf _NPROCESSORS_ONLN
printf 'Compiler: '; cc --version | sed -n '1p'
cc -std=c11 -O3 -march=native -Wall -Wextra -Wpedantic "$src/sieve.c" -o sieve
./sieve
if ! cc -std=c11 -O3 -march=native -Wall -Wextra -Wpedantic "$src/prime_test.c" -o prime_benchmark -lgmp -lm; then
  echo 'ERROR GMP benchmark unavailable; no packages installed.'; exit 3
fi
./prime_benchmark
printf 'PREFLIGHT_COMPLETE no full test executed\n'
