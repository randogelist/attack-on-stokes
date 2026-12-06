# HVR_LACUNARY_FAMILY_IRRATIONALITY

Status: B-Tier proved on paper; Lean bridge prepared, not verified.
The complete analytic provider and finite-support converse are not yet formalized.

## Theorem
Let b,d be integers with b >= 2, d >= 3, z = c/e with c >= 0 and e >= 1
integers, and w_j nonnegative integers satisfying
log(1+w_j)/d^j -> 0. Put

    H(b,d,w,z) = sum_(j>=0) w_j/(b^(d^j)+z).

This converges, and H is irrational if and only if infinitely many w_j
are nonzero. The positive diagonal operator with eigenvalue b^(-d^j)
of multiplicity w_j is trace class, and H is its HVR trace at z.

## Exact certificate
Let B_j = e*b^(d^j)+c, A_j=e*w_j, Q_N=product_(j=0)^N B_j, and
P_N=sum_(j=0)^N A_j*(Q_N/B_j). All P_N,Q_N are integers, Q_N>0.
Then

    E_N = Q_N H - P_N = Q_N sum_(j>N) w_j/(b^(d^j)+z).

If infinitely many w_j are positive, E_N > 0 for every N.
If support is finite, H is rational.

Choose 0 < eps < 1-1/(d-1). The growth assumption gives
w_j <= b^(eps*d^j) for all sufficiently large j. Therefore convergence
holds and for sufficiently large N,

    tail <= sum_(j>N) b^(-(1-eps)*d^j)
         <= 2*b^(-(1-eps)*d^(N+1)).

Indeed successive terms of this majorant have ratio at most
b^(-(1-eps)*(d-1)*d^(N+1)), eventually <= 1/2.
The denominator bound is

    Q_N <= (e+c)^(N+1)*b^((d^(N+1)-1)/(d-1)).

Thus 0 < E_N <= 2*(e+c)^(N+1) *
b^(-(1-eps-1/(d-1))*d^(N+1)) -> 0.
A rational H=a/q with integer q>0 would give q E_N a positive integer,
contradicting E_N -> 0. This proves the theorem.

The theorem applies to all binary support patterns with infinitely
many occupied levels, and to arbitrary nonnegative integer multiplicities
with the stated growth bound. It is not a claim about actual Dirichlet
zero spectral values, nor a transcendence theorem.

## Formal interface and remaining obligation
FamilyCertificate.lean defines PositiveCertificate, proves its soundness,
defines the numerator and denominator recurrences, proves their exact
clearing identity, and connects them to hvrValue through
HVR_LACUNARY_FAMILY_IRRATIONALITY_of_tail.
Here the Lean recurrences use the first n terms (n=N+1 above).
The remaining formal analytic target is to derive its positive
small-tail hypothesis from the displayed growth and infinite support
conditions; the finite-support rational direction also remains to be
formalized. All the above is independent of AHVRPNT or RH.

## Worker scope
User granted standing access permission for leaner-e-05 for this
Irrationality-operator research directory. This is an authorization
record, not an installed connection, lease, or evidence of compilation.
Native work only, exact immutable source/target binding; no polling,
assistant-local Lean, or change to the overarching MMSM goal.
