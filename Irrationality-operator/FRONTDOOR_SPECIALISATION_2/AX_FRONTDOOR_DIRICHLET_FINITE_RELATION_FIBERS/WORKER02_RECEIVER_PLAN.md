# AX06 isolated receiver support (worker 02)

Status: PREPARED_UNCOMPILED. No result or closure asserted.
Reference source: 1db2bc377aaa26866c09f973a707c2662834ef35.

The first support request fdsp2-ax06-support-1db2bc37-e02-r1 checks
SA01 (signed expansion from AX04.summable only) and SA03 (scalar identity).
Its scheduler validation has passed; native result is not yet observed.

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

Next exact work-check, once the first support request is resolved:
  package: Irrationality-operator
  target: +FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Worker02Receiver_uncompiled:leanArts
  worker: leaner-e-02

No second request has been submitted by this source batch. No local
Lean/Lake/kernel execution, explicit hashing, polling, final
certification or database admission.
