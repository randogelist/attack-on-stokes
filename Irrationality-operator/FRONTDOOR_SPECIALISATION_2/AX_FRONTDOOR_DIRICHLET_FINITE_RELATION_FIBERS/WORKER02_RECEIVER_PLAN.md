# AX06 isolated receiver support (worker 02)

Status: NATIVE_WORK_PASS for the exact AX06 bridge at 42413919c5e8b4e9c0cd1836b7b74b93792ac507.
Reference source: 1db2bc377aaa26866c09f973a707c2662834ef35.

The first support request fdsp2-ax06-support-1db2bc37-e02-r1 checks
SA01 (signed expansion from AX04.summable only) and SA03 (scalar identity).
The request finished successfully on worker 02 with exit code 0; both donor work-checks report only propext, Classical.choice, Quot.sound.

This follow-up isolates SA02. The existing AX06 quantitative proof is
adapted to ax06SubspineTerm and ax06SubspineTail rather than importing
the analytic candidate chain. It consumes only the frozen upstream
conclusions in Receiver_uncompiled.lean and the native FRONTDOOR
denominator, weight, and alphabet facts. No upstream mathematical
hypothesis is strengthened.

The new Worker02Receiver_uncompiled.lean assembles all three donors
using ax06_of_subaxioms. Its theorem ax06_worker02_receiver has the
exact original AX06 type. It proves the bridge, not the upstream
AX03, AX04 and AX05 conclusions or the full FDSP2 theorem.

The AX06 owner may select this donor route or the existing route.
No existing AX06 proof, endpoint, sub-axiom, facade or other AX
file is altered. Do not mix the two competing implementations.

Exact receiver work-check (successful second source attempt):
  package: Irrationality-operator
  target: +FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Worker02Receiver_uncompiled:leanArts
  worker: leaner-e-02

Request: fdsp2-ax06-receiver-42413919-e02-r2.
Run 48153683214 / job 147787343682 / attempt 1 / exit 0.
All three sub-axiom providers and the exact bridge compiled. The dependency
report for ax06_worker02_receiver contains only propext, Classical.choice,
Quot.sound. Three nonblocking tactic-style warnings remain. See
WORKER02_SUPPORT_EVIDENCE.json for the exact source-bound receipt.

## Handoff

Import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Worker02Receiver_uncompiled
and use ax06_worker02_receiver K as the proof of the existing AX06 proposition.
The existing public facade and competing native provider are untouched.
Integration into those modules and the shared capstone requires its own
work-check. Upstream AX03–AX05 conclusions are not established by this bridge.
No final certification or database admission is claimed.
