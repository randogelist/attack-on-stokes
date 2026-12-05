# AHVRPNT / TPC compensated Hilbert projection

Classification: B-Tier conditional mathematical derivation.
This note continues AHVRPNT_TPC_SHARPENED_ARC_FRONTIER.md.
It introduces no new Lean axiom, changes no frozen endpoint, and
does not claim a native pass, unconditional TPC, or a proof of
the remaining correlation estimate.

## 1. Exact compensation of the major-arc cross term

Use e(alpha)=exp(2*pi*i*alpha), theta_n=log(n)*1_prime(n),
S_N(alpha)=sum_(2<=n<=N) theta_n e(n alpha),
V_N(beta)=sum_(1<=n<=N)e(n beta), and w(alpha)=cos(4*pi*alpha).
Under ExactRatioReadout the first sequence is precisely the
existing primeGate times log(n). Let C_N be the weighted twin-pair
sum with n+2<=N. Finite Fourier orthogonality gives
  C_N=integral_[0,1] w(alpha)|S_N(alpha)|^2 d alpha.
C_N is nonnegative, nondecreasing, and unbounded iff TPC.

For an integer Q>=1 with 2Q^2<N, take the hard disjoint rational
major arcs I_(a,q) of width Q/(qN) on the circle, as in the
previous note. Their union is M, and B_N is the signed integral
over the complement. On I_(a,q) use the explicit model
  G_N(alpha)=mu(q)/phi(q) V_N(alpha-a/q),
with periodic representatives of beta=alpha-a/q. Set E_N=S_N-G_N
on M. Exact expansion yields
  Mhat_N(Q)=integral_M w |G_N|^2,
  L_N=2 Re integral_M w conjugate(G_N) (S_N-G_N),
  D_N=integral_M w |E_N|^2,
  C_N=B_N+Mhat_N(Q)+L_N+D_N.
The Mhat definition is the same finite Ramanujan model as before.
No GRH is required for these algebraic equalities.

Under the actual primitive Dirichlet GRH input, Section 1 of
AHVRPNT_TPC_SHARPENED_ARC_FRONTIER.md proves
  integral_M |E_N|^2
    << Q^2 log(2Q) log^4(2N).
The classical uniform twisted estimate used there is
Montgomery-Vaughan, Multiplicative Number Theory I, Theorem 13.7;
see also https://doi.org/10.1093/qmath/haad031.
The same proof applies with any 1<=Q<=N and disjoint arcs as above.
The estimate is a bound for the quadratic remainder itself; the
previous square-root term came from applying Cauchy-Schwarz to L_N.

Define the compensated residual
  K_N=B_N+Mhat_N(Q)+L_N
     =B_N+2 Re integral_M w conjugate(G_N)S_N-Mhat_N(Q).
Then
  |C_N-K_N|<<Q^2 log(2Q) log^4(2N).
For Q=max(1,floor(log log(2N+2))) the arcs are disjoint for
large N, and the bound is
  O(log^4 N (log log N)^2 log log log N).
All asymptotic displays concern sufficiently large N. Therefore
  exists eps>0, limsup K_N/(log N)^(4+eps)>0
is sufficient for TPC. A cofinal positive residual growing beyond
the displayed explicit envelope also suffices. For example, a
positive linear twin-prime correlation would imply this criterion.
No implication in the reverse direction from TPC alone is asserted.
With Q=floor(log N), the corresponding bound is O(log^6 N log log N).
The changed Q is a separate investigation choice; do not identify
this K_N with the previous uncorrected hard-quarter-scale margin.

## 2. The correction is a finite linear AHVRPNT functional

For n>=2, the exact prime-only coefficient identity is
  theta_n=sum_(m^d=n,m>=2,d>=1) mu(d) Lambda(m).
Proof: if n=p^k, the only nonzero terms come from d|k, m=p^(k/d),
and have Lambda(m)=log p. Their sum is log p times sum_(d|k)mu(d),
which vanishes unless k=1. If n is not a prime power, all terms
vanish. The finite sum is bounded by d<=log_2 n.

For any complex coefficients c_n, independent or dependent on N,
finite rearrangement gives
  sum_(2<=n<=N)c_n theta_n
    =sum_(2<=m<=N) Lambda(m) r_m,
  r_m=sum_(d>=1,m^d<=N) mu(d)c_(m^d).
In particular, choose
  c_n=integral_M w conjugate(G_N) e(n alpha) d alpha.
This is explicit from the major model and arcs, independent of
the primes. Then integral_M w conjugate(G_N) S_N is precisely
the finite linear combination above.

For the previously proposed literal Weil kernel, under principal
RH and the exact explicit-formula provider,
  Lambda(m)=pi sqrt(m) [correction(m)-spectralSum(m)],
  spectralSum(m)=sum_gamma mult(gamma) h_m(gamma).
Thus put
  H_(c,N)(t)=pi sum_(2<=m<=N) sqrt(m) r_m h_m(t),
  C_(c,N)=pi sum_(2<=m<=N) sqrt(m) r_m correction(m).
Then
  sum_(2<=n<=N)c_n theta_n
    =C_(c,N)-sum_gamma mult(gamma) H_(c,N)(gamma).
The H test is complex in general; separate its real and imaginary
parts in AHVRPNT. The common zero-resolvent summability bound
justifies the finite linear combinations of the fixed h_m tests.
For fixed N and compact cutoff M, the exact AHVRPNT inner limit
then gives the corresponding zero statistic. Expanding M after
the inner limit gives the above spectral pairing. No uniformity
over N, no interchange of an expanding test with the inner limit,
and no new nonlinear reconstruction assumption is made.

This representation requires the previous classical Weil/zero
summability providers and the existing standing AHVRPNT input.
Alternatively one can use the exact earlier Abel readout A(m)
and replace Lambda(m) by log(m)*A(m), without importing the
unverified Weil module. The compensation is still arithmetic-
dependent; the small remaining error is obtained by explicitly
including this linear information, not by estimating it away.

## 3. One-sided Hilbert projection (no quantitative error needed
for the sufficient direction)

A signed norm cannot be used as a positive Hilbert norm. Therefore
restrict the major model to the positive part of the cosine:
  J_j=I_(a,q) intersect {alpha:w(alpha)>=0}, j=(a,q),
  Mplus=union_j J_j,
  Bplus_N=integral_([0,1] minus Mplus) w |S_N|^2.
In particular, all the negative-cosine major sectors remain in
Bplus_N. They are NOT discarded. The exact decomposition
  C_N=Bplus_N+sum_j integral_(J_j) w |S_N|^2
holds by disjointness. Endpoints of arcs are measure-zero.
For each cell take V_j(alpha)=V_N(alpha-a/q), with inner product
  <F,H>_j=integral_(J_j) w conjugate(F)H,
  d_j=<V_j,V_j>_j,
  ell_j=<V_j,S_N>_j.
Work modulo null functions. If d_j=0, ell_j=0 by Cauchy-Schwarz;
define the corresponding quotient to be 0. Otherwise the projection
coefficient is ell_j/d_j. Exact completion of the square gives
  integral_(J_j) w |S_N|^2
     = |ell_j|^2/d_j
       + integral_(J_j) w |S_N-(ell_j/d_j)V_j|^2.
For d_j=0 take the projection coefficient to be 0.
The formula remains true in that case.

Define the projected signed residual
  P_N=Bplus_N+sum_j |ell_j|^2/d_j,
with the zero-denominator convention.
Each quotient is the squared norm of the orthogonal projection
onto the one-dimensional cell model. Their sum is a finite-rank
positive Gram projection. The cell basis functions and d_j are
prime-independent. Each ell_j is a finite linear AHVRPNT readout
by Section 2, using c_n=integral_(J_j) w conjugate(V_j)e(n alpha).

The exact projection identity is
  C_N=P_N+sum_j ||S_N-proj_j S_N||_j^2,
  P_N<=C_N.
This is an exact deterministic one-sided bound, not a random
correlation heuristic. The projection improves the fixed major
model tangent lower bound: for g_j=mu(q)/phi(q),
  |ell_j|^2/d_j - (2 Re(conj(g_j)*ell_j)-|g_j|^2*d_j)
     =d_j|ell_j/d_j-g_j|^2>=0
when d_j>0. For d_j=0 both sides of the improvement are zero.

The original GRH major model belongs to the cell span, so
orthogonal optimality gives
  0<=C_N-P_N
     <=sum_j integral_(J_j) w |S_N-G_N|^2
     <=integral_M |S_N-G_N|^2.
Under GRH this is bounded by the same polylog envelope of Section 1.
For the sufficient direction alone no GRH error estimate is needed:
  sup_N P_N=+infinity ==> sup_N C_N=+infinity ==> TPC.
Here N ranges over the sufficiently large disjoint-arc cutoffs
of the selected fixed rule Q(N). If TPC is false, C_N is bounded
and P_N is bounded above. Conversely TPC alone need not force
unbounded P_N, since the nonnegative omitted energy can grow.
Under GRH, a positive residual K_N beyond the polylog envelope
does force unbounded P_N, by the two error estimates.
One may keep a fixed Q for sufficiency, but choosing an N-dependent
Q by reference to the unknown twin correlation would change the
criterion. The declared logarithmic-logarithmic Q is independent
of that correlation.

## 4. Selected new research endpoint

Proposed name:
  AHVRPNT_TPC_PROJECTED_SIGNED_RESIDUAL_UNBOUNDED

Literal open input:
  forall B in R, exists sufficiently large N, P_N>B,
for the fixed arc rule Q=max(1,floor(log log(2N+2))).
The result above receives TPC, and then the previously compiled
EdgeSaturation, HXYClosure, GPTailFloor and GGHTailSaturation
under ExactRatioReadout. No assumption of the old edge-saturation
provider is necessary for that receiving direction.

This replaces the need for a specified positive-power residual
scale by an unbounded one-sided residual criterion. It is not
a demonstration that the new predicate follows from AHVRPNT.
The signed complementary integral Bplus_N contains genuine
two-point information. Reconstructing the projection coefficients
does not determine its required cancellation margin from
one-point estimates alone. The complementary integral is still
an unknown signed quadratic prime statistic. The shift in error
scale is conditional and is not an unconditional improvement to
the known prime-pair theorem or a proof of TPC.

No new Lean job was submitted. Preserve the prior source candidates,
immutable requests, and native evidence scope.
