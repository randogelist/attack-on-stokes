# AX05 — conditional subspine

Classification: PREPARED_CONDITIONAL_UNCOMPILED.
Parent source: `e8dd77a201b063e4e8d6989ec65b1259526ec092`. Provider pin unchanged.

## Exact isolated root

Package: `Irrationality-operator`.
Module: `FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.SubspineMain_uncompiled`.
Named target: `+FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.SubspineMain_uncompiled:leanArts`.
Assigned worker: `leaner-e-05` (operator's standing AX05 assignment).

## Sub-axiom decomposition

* AX05_SUBAX_INTERIOR_WEIGHT_LOWER: eventual comparison of the actual
  clipped weight with the positive real denominator power.
* AX05_SUBAX_DENOM_GEOMETRIC_BOUND: eventual geometric bound for the
  fixed exponential divided by the actual cubic denominator power,
  independently of weights and maximal digits.

These are explicit Prop parameters, not global Lean axioms. The bridge
uses positive-denominator comparison and geometric convergence, then
the exact j+1 shift. Maximal-digit summability and all-index tail
estimates still use the original parent native endpoints through
supplications 01, 04 and 05. Supplication 02 discharges the first
sub-axiom via the parent's eventual clipping theorem.

Exports:
`ax05_of_subaxioms` from both explicit premises;
`ax05_of_denom_geometric_bound` from the second premise alone.

The shared Contract_uncompiled.lean contains the unchanged receiver and
maximalDigitTerm. The original unconditional proof candidate and its
public facade remain accessible with the same declaration names.
The isolated conditional module avoids the old uncompiled growth proof
and the unrelated top-level Dirichlet series endpoint. No other AX,
global FDSP2 assembly, Lake configuration, or FRONTDOOR parent source
is modified. Recursive AX05 Lake globs already register the new modules.

A successful conditional native work check would establish elaboration
of these implications, not the remaining premise, ax05_native, full
FDSP2, final certification, or database admission. No local Lean, Lake,
kernel audit, explicit hashing, or provider adoption.
