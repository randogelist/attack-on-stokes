#!/bin/bash
set -euo pipefail
export LC_ALL=C
src="$(cd -- "$(dirname -- "$0")" && pwd)"
work="$(mktemp -d "$PWD/.c-preflight-e01.XXXXXXXX")"
trap 'rm -rf -- "$work"' EXIT
cd -- "$work"
python3 -I -B -c 'import json,os,sys
lease=json.loads(os.environ["LEANER_NATIVE_LEASE"])
if lease.get("slot")!="01" or not lease.get("request","").startswith("prime-c-preflight-v2-e01-"):
    sys.exit("ERROR wrong native lease binding")
print("C_PREFLIGHT_ONLY request="+lease["request"]+" worker=leaner-e-01 source="+lease["source"],flush=True)'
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
