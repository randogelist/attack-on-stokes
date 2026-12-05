# Minimal axiomatic GP trace closure

Classification: DUMMY / CONDITIONAL_FORMAL_WORK_CHECK.
The immediate target is native formal closure under explicit assumptions.
The ordinary fixed-anchor and moving-dual proof candidates are preserved.

## Inputs and exact endpoints

The isolated receiver imports the existing AttackOnTPC.ArithmeticCore
and PrimeQuarterGap modules and uses the same literal Nat.Prime-based
TwinPrimeConjecture, GP and GGH predicates. It does not import the
unverified TPC analytic modules or the literal AHVRPNT theorem. The
upstream real sequence A(n) is an abstract interface for the proposed
normalized AHVRPNT/HVR readout. Its construction from the critical-line
zero measure remains a separate obligation.

AX01: A(n) = Lambda(n)/log(n) for n>=2.
AX02: for each B in R there is X with B < F(X), where
  gate(n)=max(0,2*A(n)-1) for n>=2, and 0 otherwise;
  F(X)=sum_{0<=n<X} gate(n)*gate(n+2).

The readout itself is an admitted data declaration in the isolated
Admitted module. Under AX01 the gate is exactly the prime indicator,
and the pair weight is exactly the existing arithmetic Gram diagonal.
Consequently F is the finite-coordinate trace of G_2; it also equals
the finite-coordinate trace of (I-Q_2)^(-1)-I for Q_2=G_2/2 on paper.
The actual bounded-operator and essential-spectrum theory is not
formalized by this module.

If the tail starting at R has no twin primes, F(X)<=R for every X:
the trace stabilizes after R. This contradicts AX02. Conversely,
cofinal twin primes extend any finite prefix with another unit
trace contribution, yielding unbounded F. Thus the parameterized
TPC_IFF_UNBOUNDED_TRACE is exact under AX01.

TRACE_GP_GGH_TPC_CONDITIONAL proves the combined receiving result.
AXIOMATIC_TRACE_GP_GGH_TPC supplies the admitted inputs; the terminal
AXIOMATIC_TRACE_TPC is a theorem, not an axiom. AX02 is TPC-equivalent
under AX01, so the closed conditional term is not independent
mathematical evidence for TPC.

Native target: +AttackOnTPC.AxiomaticTraceAdmitted:leanArts.
Worker: leaner-e-01, active assignment in this TPC thread.
The #print axioms output is requested only as part of the assigned
native work check. No local execution, no polling, no final
certification, no promotion of conditional supply, and no goal change.
