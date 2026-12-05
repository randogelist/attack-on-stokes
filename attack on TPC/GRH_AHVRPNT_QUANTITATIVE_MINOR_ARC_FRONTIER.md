# Quantitative GRH--AHVRPNT bridge and the two-point minor-arc frontier

Classification: B-Tier conditional mathematical derivation. No new axioms,
Lean verification, unconditional TPC conclusion or promotion of old receipts.
The previously submitted Weil receiver is kept unchanged.

## 1. GRH supplies the literal fixed-test sharp-cutoff AHVRPNT limit

For a fixed primitive Dirichlet character chi of conductor q let
delta=1 for q=1 and 0 otherwise. In the actual project normalization set
  psi_chi(u)=sum_{n<=u} Lambda(n) chi(n),
  E_chi(u)=psi_chi(u)-delta*(u-1).
GRH gives E_chi(u)=O_q(sqrt(u) log^2 u) for u>=2. Partial summation gives,
for s=1/2+b+it, b>0,
  D_X(s)=sum_{n<=X} Lambda(n) chi(n)n^{-s}
         -delta*integral_1^X u^{-s}du
        = E_chi(X) X^{-s} + s*integral_1^X E_chi(u)u^{-s-1}du.
Here E_chi(1)=0. The infinite integral is analytic on Re(s)>1/2 and
agrees by continuation with -L'/L(s,chi)-delta/(s-1); the apparent
principal pole cancels. Its tail is bounded by
 C_q X^{-b} [log^2 X + |s|(log^2 X/b+2 log X/b^2+2/b^3)].
For b=b_X=1/sqrt(log X), uniformly on any fixed |t|<=T, this is
 O_{q,T}(exp(-sqrt(log X)) (log X)^(5/2)).

Using the literal completion correction in AHVRPNTSharpCutoffClosure,
approxResponse is consequently the real logarithmic derivative of the
actual completed entire L-object plus that uniformly vanishing error.
For q=1 the removed principal pole contributes precisely 1/(s-1);
for other primitive characters the correction is the log derivative of
the conductor and gamma factors. The standard completed-L Hadamard
log derivative, whose real constant cancels by the reflected functional
equation, gives under GRH
  (1/pi) Re(F'_chi/F_chi)(1/2+b+it)
     = sum_gamma m_gamma P_b(t-gamma),
  P_b(v)=(1/pi)b/(b^2+v^2).
The sum is over the actual critical-line zeros with multiplicity.
The classical zero count O_q(T log(2+T)) gives
sum_gamma m_gamma/(1+gamma^2)<infty. For f in C_c(R,R),
integrate the last display against f. Each term tends to m_gamma f(gamma);
for distant ordinates the integral is bounded by a constant depending on
f times m_gamma/(1+gamma^2), uniformly for 0<b<=1. There are finitely many
remaining zeros. Dominated convergence and the compact-uniform sharp
cutoff error give
  primeStatistic(chi,X,f) -> zeroStatistic(chi,f).
The argument covers every fixed primitive chi; the constants need not
be uniform for the asserted pointwise-in-character AHVRPNT definition.
Thus classical GRH for the actual primitive Dirichlet family implies
the literal standing AHVRPNT hypothesis on paper. Universal RH implies
this only when its family has the requisite actual Dirichlet coverage.
This direction does not assert the converse. In particular AHVRPNT plus
covered Universal RH cannot be treated as an additional independent
number-theoretic hypothesis beyond Universal RH.

Sources for the classical inputs:
https://kskedlaya.org/ant/chapter-11.html
https://academic.oup.com/qjmath/article/74/4/1505/7240642
https://openmaths.org/courses/NT-DIRL/NT-DIRL-05.html

## 2. Use the actual reconstructed prime gate

Let e(alpha)=exp(2*pi*i*alpha), and use the exact Weil readout
A(n)=Lambda(n)/log(n) for n>=2. Its previous prime gate b_n is exactly
the prime indicator. Define
  S_N(alpha)=sum_{2<=n<=N} log(n)*b_n*e(n alpha)
           =sum_{p<=N} log(p)*e(p alpha).
At each fixed N its coefficients are also the ordered AHVRPNT
readouts constructed in WeilKernel. Finite sums and products commute
with the two ordered limits; no uniform growing-N claim is required.

Fourier orthogonality gives the exact real two-point coefficient
  C_N=integral_0^1 |S_N(alpha)|^2 cos(4*pi*alpha) d alpha
     =sum_{p+2<=N, p,p+2 prime} log(p)log(p+2).
This uses prime-only weights and hence needs no subtraction of proper
prime powers. C_N is nondecreasing, and TPC iff C_N is unbounded.

## 3. Quantitative major arcs under GRH

Fix 0<epsilon<1/3 and Q=floor(N^(1/3-epsilon)).
On the circle take disjoint reduced rational arcs
  M(a,q)={a/q+beta : |beta|<=Q/(qN)}, q<=Q, (a,q)=1.
Disjointness follows from 2Q^2<N for large N. Write M for their union
and m for its complement. Put V_N(beta)=sum_{1<=n<=N} e(n beta).

The GRH bound for primitive characters extends to imprimitive
characters by removing prime powers at primes dividing q, and to
prime-only sums by subtracting proper prime powers. Uniformly for
q<=Q and x<=N this gives
  sum_{p<=x} log(p)chi(p)=delta_chi*x+O(sqrt(N) log^2(2N)).
Expand e(a u/q) on the unit group in Dirichlet characters. The
coefficients have squared moduli summing to one by finite Parseval,
so their absolute sum is <=sqrt(phi(q))<=sqrt(q). The principal
coefficient is mu(q)/phi(q). Nonunit prime terms have total weight
<=log q. Partial summation in beta therefore gives
  S_N(a/q+beta)=mu(q)/phi(q) V_N(beta)+E(a,q,beta),
  |E| << sqrt(q N) log^2(2N)*(1+N|beta|).
The harmless O(1) from x versus floor(x) is included in this error.

The squared error integrated on the disjoint arcs is bounded by
  << log^4(2N) sum_{q<=Q} phi(q)
          [Q+Q^2/q+Q^3/q^2]
  << Q^3 log^5(2N).
For every eta>0, 1/phi(q)<<_eta q^{-1+eta}, giving for the integrated
squared main term O_eta(N Q^eta). Indeed phi(q)>=q/2^omega(q)
and 2^omega(q)<<_eta q^eta. Cauchy--Schwarz controls the cross term
by O_eta(sqrt(N) Q^((3+eta)/2) log^(5/2)(2N)). Choose eta sufficiently
small relative to epsilon. Both errors are o(N).

The main term, after summing the reduced numerators a, is
  sum_{q<=Q} mu(q)^2 c_q(2)/phi(q)^2
    * integral_{|beta|<=Q/(qN)} |V_N(beta)|^2 cos(4*pi*beta)d beta.
The sine part cancels by symmetry. The full-circle integral of the
last kernel is N-2. The bound |V_N(beta)|<<min(N,1/|beta|) on
[-1/2,1/2] bounds the omitted integral by O(qN/Q).
For squarefree q, |c_q(2)|<=2. The total weighted truncation error
is O_eta(N Q^{-1+2eta}) for eta<1/2, hence o(N).
The absolutely convergent Ramanujan series has Euler product
  S(2)=sum_q mu(q)^2 c_q(2)/phi(q)^2
      =2 product_{p>2}(1-1/(p-1)^2)>0.
We obtain
  integral_M |S_N(alpha)|^2 cos(4*pi*alpha)d alpha
      = S(2) N + o(N).
This is a classical circle-method major-arc computation with a
specified GRH range, not a new unconditional prime-pair theorem.
Background:
https://doi.org/10.1017/S0305004122000251
https://terrytao.wordpress.com/2017/07/06/correlations-of-the-von-mangoldt-and-higher-divisor-functions-i-long-shift-ranges/

## 4. Remaining conditional sufficient estimate

Write B_N=integral_m |S_N(alpha)|^2 cos(4*pi*alpha)d alpha.
Under GRH, C_N=S(2)N+B_N+o(N).
Thus the single additional estimate
  limsup_{N->infty} B_N/N > -S(2)
suffices for TPC (indeed C_N>=cN on an unbounded subsequence).
It also suffices for the already compiled shifted Hausdorff edge,
HXY, GP and GGH receiving endpoints. This is stronger than TPC:
TPC by itself does not imply a positive linear limsup for C_N/N.

Proposed endpoint: AHVRPNT_TPC_SIGNED_MINOR_ARC_MARGIN.
The sign matters; the elementary absolute L^2 bound O(N log N)
does not establish the needed order-N cancellation estimate.
One-point RH or AHVRPNT reconstruction, even for all characters,
does not presently prove this signed two-point inequality. The
remaining task is a correlation estimate, not another positivity
or exact coefficient reconstruction axiom.

No new Lean job: the existing WeilShiftedAdmitted request is still
without matching terminal native evidence in this work batch.
No project goal or provider-pin change.
