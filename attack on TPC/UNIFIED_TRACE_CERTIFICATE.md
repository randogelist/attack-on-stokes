# Unified TPC trace certificate

Classification: CONDITIONAL_FORMAL_WORK_CHECK. The earlier minimal trace
receiver passed at source b1585476e6060e713ba0545311b49ec7a3d284f6,
Leaner 01, run 47567277090, job 145821838346. That receipt covers the
prior source, not the new unified modules.

For a real sequence A, retain F_X = finiteTrace(A,X), and let
E_R = sum_(2<=n<=R) |A(n)-Lambda(n)/log(n)|, with the empty sum zero.
Define U_(R,X) = F_X-R-(R+1)(1+|F_X|)E_R. The single condition is

  for every natural R there exists a natural X with U_(R,X)>=0.

The nonnegative penalty gives F_X>=R. The inequality and R>=0 give
(R+1)(1+|F_X|)E_R <= F_X-R <= |F_X| < 1+|F_X|.
Hence (R+1)E_R<1. Every fixed summand in E_R is nonnegative, so any
fixed nonzero defect contradicts the bound for a sufficiently large R.
This proves ExactRatioReadout A. The trace bound gives TraceUnbounded A.
Conversely exactness makes all E_R zero and trace unboundedness supplies
a witness for every R.

Thus the single scalar inequality is exactly equivalent to the two
previous inputs, for the SAME supplied sequence. Equivalently, for
each R there exist X and b with U_(R,X)=b^2. This is a scalar Gram
square, not a construction of a dynamical NSE GGH operator.

The new admitted module assumes only the existential unified certificate
and derives the actual existing GP/GGH/TPC endpoint types. It introduces
one axiom declaration, not a direct TPC axiom. Since choosing the true
von Mangoldt ratio as the sequence is permitted in the existential
statement, the existential certificate is exactly equivalent to TPC.
This is a useful unification of the receiving interface, not a new
arithmetic estimate or an unconditional theorem. In particular the
upstream identification of A with the actual AHVRPNT/HVR readout is
not constructed or assumed to follow from this module.

Native target: +AttackOnTPC.UnifiedTraceAdmitted:leanArts.
Worker: leaner-e-01. The old two-input module is retained. The root
MMSM goal, provider revision, and prior evidence scope are unchanged.
New theorem dependency readouts are included in the authorized native
build. No assistant-local Lean or kernel execution, polling, final
certification, database admission, or unconditional publication.
