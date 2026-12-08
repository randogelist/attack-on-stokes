# AX03 conditional subspine

Classification: conditional Lean source; no native pass claimed by this record.

Exact endpoint:
`NumberTheory.FrontdoorSpecialisation2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT_of_subaxioms`.

The conclusion is the unchanged `AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT`.
The original coefficient-independence and zero-coordinate inputs remain inside
that proposition. The five sub-axioms are explicit theorem premises, not
global axioms. No premise assumes the full AX03 or FDSP2 conclusion.

| Sub-axiom | B-Tier stage | Retained direct proof candidate |
|---|---|---|
| AX03_SUBAX_01 | B03.1 | supplication_01/LeastCoefficient_uncompiled.lean |
| AX03_SUBAX_02 | B03.2 | supplication_02/CubicMajorant_uncompiled.lean |
| AX03_SUBAX_03 | B03.3–B03.4 | supplication_03/DirichletShiftExpansion_uncompiled.lean |
| AX03_SUBAX_04 | B03.5–B03.6 | supplication_04/NormalizedRemainder_uncompiled.lean |
| AX03_SUBAX_05 | B03.7 | supplication_05/EventualLowerBound_uncompiled.lean |

SUBAX01 supplies the least positive surviving index and its zero prefix.
SUBAX02 and SUBAX03 feed SUBAX04; the same index, its nonvanishing and
SUBAX04 feed SUBAX05. The conditional endpoint assembles all required clauses.

The existing AX03 interface now imports AX02's declaration-only main endpoint
rather than the aggregate AX02 facade. This isolates the work-check import
closure from parallel unfinished AX02 native providers; no theorem type changes.
The AX03 facade retains the direct proof candidate and exposes the conditional
endpoint as an additional entry. The isolated work-check module does not import
the direct proof candidate or its supplications.

Package: Irrationality-operator
Target: +FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.subspine.ConditionalEndpoint_uncompiled:leanArts

Existing Lake recursive globs register the module.
The original direct proof candidate and global FDSP2 target remain unchanged.
The five sub-axiom propositions remain to be discharged; conditional compilation
does not establish unconditional AX03 or final certification.
