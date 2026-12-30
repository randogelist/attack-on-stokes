# Positive Collatz density via weighted carries

Let $A(X)$ count the positive integers through $X$ that reach 1 under the
ordinary Collatz map. [Averaged.ordinary_density](LayerBound.lean#L58-L67)
proves that the limit exists and gives the unconditional lower bound

$$
\lim_{X\to\infty}\frac{A(X)}{X}=\delta,\qquad
\frac{1}{8\ln(4/3)\,4^{3^{T-1}}}\le\delta\le1,\qquad T=2^{5694}.
$$

[Weighted carries and summed offsets](Weighted-carries.md) reduce the starting
depth from $2^{258780}$ in the [earlier proof](LadderBound.lean) to $2^{5694}$.
This bound leaves the exact density open.
The [interval argument](Density-bound.md) gives $\delta>45/2^{54590}$
**conditionally**. Its [Lean theorem](RidgeRecords.lean#L179-L181) requires a
family of weighted orbit records for every sufficiently large cutoff.
Constructing those families remains open in this package.

## Scope of the check

On 30 December 2026, Leaner-02 checked all 34 modules with Lean 4.33.0
and cached imports from [base 2c3f98d389c2](https://github.com/randogelist/attack-on-stokes/tree/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne).
The [compiler log](Lean-check-34.txt) includes the axiom reports and warnings.
The [verification record](Verification.md) describes the isolated run before
publication. The 47 files accompanying this page reproduce the original
source and evidence package byte for byte.

Several imported modules have changed since that run. This directory sits
outside the active Lean library so the snapshot can be replayed against its
own base. A [separate development](https://github.com/randogelist/attack-on-stokes/blob/ce5d24db1dced96dc5a19b3e8daf16c2c42e2882/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Optimized.lean#L277-L289)
states the stronger estimate $\delta>10^{-10^{10^{723}}}$.
The check recorded here covers only the snapshot on its pinned imports.

## Replay on an assigned native worker

Use an isolated checkout of the base revision, its matching native Mathlib433
dependencies and an isolated copy of the compatible Lake cache. Set
`PACKAGE` to the absolute path of this published directory and
`LAKE_CACHE_DIR` to the cache copy. From `Local_bin/CollatzDeltaOne`
in the base checkout, run the following in Bash with Lean 4.33.0 on the path.

~~~bash
set -euo pipefail
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:?Set the worker cache path}"
export LAKE_ARTIFACT_CACHE=true LEAN_NUM_THREADS=6
lake --no-cache --no-build build +CollatzDeltaOne.Positive.Trimmed.Check:leanArts
files=("${PACKAGE:?Set the snapshot path}"/*.lean)
test "${#files[@]}" -eq 34
cp -- "${files[@]}" CollatzDeltaOne/Positive/
bash "$PACKAGE/recheck.sh"
~~~

The [script](recheck.sh) invokes Lean with `-j4` in dependency order.
It uses [guard.py](guard.py) and a per-module timeout. The numerical
[carry calculation](check-carries.py) and [return search](returns.cpp)
are separate from the Lean proof.
