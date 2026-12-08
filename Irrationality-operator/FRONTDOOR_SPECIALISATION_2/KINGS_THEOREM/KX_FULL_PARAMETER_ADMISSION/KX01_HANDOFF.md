# KX01 — public endpoint handoff

The aligned KINGS_THEOREM assembly consumes exactly `KX01Endpoint`,
which has two fields: `CoarseCodeAdmission` and `FullRangeSummability`.
The original conditional provider remains unchanged. The new
`main-endpoints/NativeProvider.lean` supplies both fields from actual
FRONTDOOR/AX04 theorem terms without additional mathematical conditions.

Public work target:

    +FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.Target_Theorem:leanArts

Declaration: `NumberTheory.FrontdoorSpecialisation2.Kings.KX01_native`.

Other KX nodes can consume `kx01_native.admission`,
`kx01_native.summability`, `kx01_fullCode_value`,
`kx01_fullCode_dirichletLSeries`, and `kx01_absoluteSummability`
through the new native provider module after the matching work check.

The stronger historical detailed record `KX01` includes the quantitative
maximal-digit bounds and growth needed for the eventual analytical KX03
construction. Its existing candidate remains independent and is not part
of this first isolated public work target.

Status: source prepared; native work pass not yet established.
No project-goal change, final certification, database admission, or
binary publication is claimed.

## Quantitative KX03 handoff

The separate target `Quantitative_Target_Theorem.lean` assembles the full
existing `KX01` record with no residual mathematical provider arguments.
The maximal-digit bound uses the parent tail directly; growth reuses the
AX05 denominator estimate at the fixed interior exponent one.
The new pairwise provider bounds absolute digit differences by one maximal
digit, their shifted sum by the original full-family tail bound, and the
scaled digit difference uniformly by an arbitrarily small epsilon.

Exact check: `+FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.Quantitative_Target_Theorem:leanArts`.
The public KX01 target and its request are unchanged. All new quantitative
proof bodies are prepared candidates until a matching native work pass.

## Relative tail for KX03

The independent `supplication_07/RelativeTail_uncompiled.lean` supplies the
integer separation lemma and relative absolute tail bound. With zero-indexed
j and D = |variableTerm b d.val j - variableTerm b c.val j|, distinct digits
give 1 / denom b (j+1) <= D. Consequently the tail after j is at most
2 D / weight b 1 (j+1). The weight is at least 16, so three times that
tail is bounded by D/2, matching the KX02 factor-three band. The source
uses no new mathematical provider hypotheses. This module is a prepared
cross-inference candidate, not included in either previously submitted target.
