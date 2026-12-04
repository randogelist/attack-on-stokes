# Nativizer 04 — ENNReal arithmetic foundation

Batch N04.5. Static source closure prepared; not compiled.

* Pinned Mathlib revision: db584cd6d46c92f209a44c0f1c829460d327499d.
* 504 source modules reused from Nativizer01 (including all 208 N04.4 order modules).
* 153 additional upstream modules; 44,396 additional upstream Lean lines.
* 657 total upstream modules; 176,559 total upstream Lean lines.
* All 657 matched existing upstream Git blob identifiers and are reachable from
  Mathlib.Data.ENNReal.Operations in the recorded acyclic import graph.
* Zero unresolved Mathlib edges in that graph.

## Isolated receiving target

Package `LeanCutout/MathlibNative/Nativizer04ENNReal`, target `Nativizer04ENNReal`.
The original Mathlib source names and license are retained. The isolated package
has no external Mathlib package requirement. Remaining dependencies are pinned
non-Mathlib packages and Lean core; do not combine this local Mathlib library
with the ordinary live Mathlib package.

The isolated ENNRealCore and CompleteLatticeCore provide a source candidate for
finite cancellation and the bounded complement/supremum identity. The
project-side ENNRealCore is the same proof text with its import path adapted.
N04.3 WindowContinuity.one_sub_iSup now calls that core without changing its
statement. The canonical MMSM Window caller is unchanged. The residual shared
arithmetic/measure dependencies remain explicitly recorded.

No Lean execution, native work pass, verified replacement, certification,
or binary publication is claimed.
