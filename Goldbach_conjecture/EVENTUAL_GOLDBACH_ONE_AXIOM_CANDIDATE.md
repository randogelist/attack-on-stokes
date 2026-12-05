# Eventual Goldbach — Fourier split axiom elimination candidate

Source baseline: 08267f2695a693e44eaf9cca475af23b781c2f9d. The two-axiom submission
eventual-goldbach-quarter-08267f26-e02-r1 remains immutable. No new native
observation of that request is available here, and no retry is submitted.

## On-paper derivation

Let P_N consist of primes p<N. For e(t)=exp(2*pi*i*t), the real part of
S_N(alpha)^2 e(-N alpha) expands exactly as

    sum_{p,q in P_N} log(p) log(q)
      cos(2*pi*(p+q-N)*alpha).

The integral over [0,1] of the cosine is 1 if p+q=N, otherwise 0 by the
sine antiderivative (the frequency p+q-N is an integer). Finite sum
linearity then recovers the exact ordered weighted prime-pair count,
including the diagonal once. For fixed p<N with p prime, the only possible
q is N-p; it lies below N because p>0. This agrees with FiniteCore.weightedCount.

Each literal major arc is measurable: its defining condition on alpha is
a closed interval (or empty for inadmissible q,a), intersected with [0,1).
The countable union over q,a and the integer translates is measurable.
The continuous finite prime integrand is integrable on [0,1], hence on the
two complementary measurable subsets. Additivity gives

    weightedCount(N) = majorContribution(N) + minorContribution(N).

This is unconditional. No RH, AHVRPNT, or minor-arc estimate is used.

## Prepared proof modules

- BinaryFourierNativeCandidate.lean: finite expansion, integer cosine
  orthogonality, prime-pair counting, full integral, measurable arc split.
- EventualGoldbachOneAxiomCandidate.lean: uses the native split candidate
  and reuses the already declared conditional quarter-scale major-arc
  adapter. Literal Dirichlet coverage, Universal RH and the open minor-arc
  margin are explicit theorem parameters.
- EventualGoldbachOneAxiomAudit.lean: proposed theorem-level audits.

Expected remaining project axiom dependency of the new capstone:
GoldbachConjecture.EventualGoldbachAxioms.quarterScaleMajorArc_of_primitiveGRH.
The old Fourier split axiom still exists in the historical module, but the
new capstone does not reference it. This expected dependency reduction is
not established until matching Lean elaboration and axiom readback.

The receiving spine retains every positive eta with epsilon=eta/2.
No final arithmetic certificate, Goldbach target, or Universal RH
inhabitant is introduced.

## Native boundary

Prepared/static-inspected Lean source only. The proof bodies and exact
Mathlib signatures still need native checking. No Lean/Lake/kernel audit,
no CI state polling, and no additional compile request in this work batch.
The original aggregate import is unchanged; the proposed next independent
target is +GoldbachConjecture.EventualGoldbachOneAxiomAudit:leanArts.
This target must be explicitly assigned to an E: worker before execution.
The original MMSM/GGH goal and workflow pin are unchanged.
