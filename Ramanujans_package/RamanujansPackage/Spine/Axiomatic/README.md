# AXIOM-ASSISTED SPINE — PREPARATION ONLY

The user authorized using bridges/edges as axioms for the conditional
spine work-check. This is an isolated source-level wiring scaffold.
The strict theorem bodies are retained in Spine/Main.lean and its
original receiver modules. The normal RamanujansPackage root is unchanged.

Exact future work target:
  package: Ramanujans_package
  target: +RamanujansPackage.Spine.Axiomatic.Main:leanArts
  Lean: 4.33.0

This target imports shared literal contracts and the five new axiomatic
edges, not the unverified strict analytical receiver proof bodies.

## Individual axioms

WX01_AHVRPNT_TO_WEAK_TEST_BOUND
WA01_WEAK_TEST_BOUND_TO_LOCAL_L1
WA02_LOCAL_L1_TO_COEFFICIENT_BOUND
WA03A_COEFFICIENT_BOUND_TO_RADIAL_GROWTH
WA03B_RADIAL_GROWTH_TO_QUARTER

All are individually named conditional implications. No target, AHVRPNT
inhabitant, or selected automorphic family is asserted as an axiom.
In particular arbitrary RSFamily data do not imply the open provider
hypotheses. BridgeInputs explicitly carries family-specific transport,
duality, jump analysis, exact coefficient identity, safe interval,
Vandermonde recovery and scale envelope.

The primary target consumes only WX01 finite-test transport and WA01
compact duality. The downstream closure consumes the complete BridgeInputs.
The full theorem type remains conditional, so a native work pass would
validate only the axiom-assisted wiring, not establish the analytic
provider hypotheses or an actual all-automorphic realization.

## Closure declarations

RamanujansPackage.Axiomatic.AHVRPNT_RS_SPECIALISATION_EDGE_CLOSURE
RamanujansPackage.Axiomatic.AXIOMATIC_SPINE_NODES
RamanujansPackage.Axiomatic.RAMANUJAN_AX_WA_WX_AXIOMATIC_CLOSURE

Replacement order: WA03b, WA03a, WA02, WA01, WX01. Replace one receiver
axiom at a time by a theorem of the exact same type only after proof and
matching native work evidence. This does not resolve its provider
premises automatically. The actual finite-test transport remains open.

Source basis: 19f849b93f2c3b62a32e5d7e12856b836df3f5d4.
Observed provider: 286f544daf68c3dbb0aba5f3493f105d92157d78.
No Lean, Lake, kernel audit, hashing, compiler dispatch or proof-evidence
promotion has been performed. No worker has been assigned.

## Focused work-check

The original Main target is unchanged. For a single native work-check with
explicit endpoint signatures and printed axiom dependencies, use
`+RamanujansPackage.Spine.Axiomatic.WorkCheck:leanArts`.
See [WORK_CHECK.json](WORK_CHECK.json) for the expected axiom inventory.
These expectations are not a kernel-audit result. No worker has been assigned.

The WX01 normal-form observation in ../WX01_TransportNormalForm.lean is a
separate strict proof candidate; it is deliberately not imported by this
diagnostic module. It reveals that the finite-domination contract by itself
is a reformulation under AHVRPNT, rather than a construction of transport.
