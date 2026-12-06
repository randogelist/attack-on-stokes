# HVR_LACUNARY_FAMILY_IRRATIONALITY

Status: B-Tier proved on paper; full conditional family assembly prepared
in Lean, not compiler-verified. The analytic provider is an explicit input.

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

FamilyCertificate.lean contains the candidate proof of the integer-form
criterion, exact denominator clearing, strict positivity of the actual
summable HVR tail for cofinal support, and rationality of the actual
series for eventually zero multiplicities.

The full conditional capstone is

    IrrationalityOperator.HVR_LACUNARY_FAMILY_IRRATIONALITY
    IrrationalityOperator.HVR_LACUNARY_ALL_FAMILIES

with the explicit premise LacunaryAnalyticProvider. For every b >= 2,
d >= 3, e > 0, c >= 0 and subexponential multiplicity w, it supplies
LacunaryAnalyticInputs. The four fields are:

    AX01  Summable (hvrTerm b d c e w)
    AX02  Q_n <= U_n for every n
    AX03  H - S_n <= V_n eventually
    AX04  for every epsilon > 0, U_n V_n < epsilon eventually

where n denotes the number of initial summands,

    Q_n = product_(j<n) (e*b^(d^j)+c)
    U_n = (e+c)^n exp(((d^n-1)/(d-1))*log b)
    V_n = 2 exp(-(3/4)*d^n*log b).

The theorem returns Irrational (hvrValue b d c e w) iff
InfiniteSupport w, where InfiniteSupport means
for every n there is j >= n with 0 < w_j.
The supplied inputs do not assert irrationality or integer-form soundness.

Taking eps=1/4 in the on-paper proof gives these four inputs.
For d>=3 the remaining exponential margin is at least 1/4, so
the product vanishes. The only external formal obligation of the capstone
is constructing LacunaryAnalyticProvider from its stated parameters.
This is a soft-A candidate; no compiler pass, axiom audit,
certification, or unconditional formal theorem is claimed.

## Worker scope
User granted standing access permission for leaner-e-05 for this
Irrationality-operator research directory. This is an authorization
record, not an installed connection, lease, or evidence of compilation.
Native work only, exact immutable source/target binding; no polling,
assistant-local Lean, or change to the overarching MMSM goal.
