# AHVRPNT / TPC sharpened arc frontier

Classification: B-Tier conditional mathematical derivation. This is a
new research note, not a native pass, a provider-pin change, a goal
change, or an unconditional twin-prime proof.

This note refines GRH_AHVRPNT_QUANTITATIVE_MINOR_ARC_FRONTIER.md and
keeps the existing quarter-scale SignedMinorArcCore/Admitted source
and its exact hypotheses unchanged. In addition to the classical
GRH twisted prime estimate, all calculations below assume actual
primitive Dirichlet-family coverage and exact reconstruction of the
principal prime gate. The latter is received from the existing
AHVRPNT/HVR route, not a new proof of its admitted analytical inputs.

## 1. Mean-square major-arc bound: retain the character orthogonality

Let e(t)=exp(2*pi*i*t), let S_N(alpha)=sum_(p<=N) log(p)e(p alpha),
and V_N(beta)=sum_(1<=n<=N)e(n beta). The shift-two Fourier coefficient
is C_N=sum_(p,p+2 prime, p+2<=N) log(p)log(p+2). It is nonnegative,
nondecreasing, and unbounded iff TPC. This is the actual correlation
from SignedMinorArcCore under exact readout.

Take 1<=Q with 2Q^2<N, and the same hard disjoint reduced rational arcs
|beta|<=w_q=Q/(qN) around a/q on the circle. Put L=log(2N). For every
character chi modulo q<=Q, GRH gives uniformly on 0<=u<=N
  D_chi(u)=sum_(p<=u)log(p)chi(p)-delta_chi*floor(u)
          =O(sqrt(N)*L^2).
Here delta_chi is 1 for the principal character and 0 otherwise.
This follows from the uniform GRH prime-counting estimate, including
the standard imprimitive and prime-power corrections. See:
  https://kokunoyumeto.github.io/open-math-courses-public/courses/NT-DIRL/NT-DIRL-08.html
  Montgomery-Vaughan, Multiplicative Number Theory I, Theorem 13.7.

Exact Stieltjes summation, since D_chi(0)=0, gives
  E_chi(beta)=sum_(p<=N)log(p)chi(p)e(p beta)-delta_chi V_N(beta)
             =e(N beta) D_chi(N)
              -2*pi*i*beta*integral_0^N D_chi(u)e(u beta)du.
The full real-line Fourier Plancherel identity and (a+b)^2<=2a^2+2b^2
in absolute value give
  integral_{-w_q}^{w_q}|E_chi(beta)|^2 d beta
    << N L^4 w_q + N^2 L^4 w_q^2
    = L^4 (Q/q+Q^2/q^2).
In particular no pointwise factor (1+N|beta|)^2 needs to be
integrated separately.

On the unit group G_q=(Z/qZ)^*, write
  e(u/q)=sum_chi c_chi chi(u),
  c_chi=1/phi(q) sum_(u in G_q)e(u/q) conjugate(chi(u)).
Finite Parseval gives sum_chi |c_chi|^2=1. The principal coefficient
is mu(q)/phi(q). For reduced a, the error after subtracting the
major main term mu(q)V_N(beta)/phi(q) is
  E_{a,q}(beta)=sum_chi c_chi chi(a) E_chi(beta)+R_{a,q}(beta)
where R comprises the primes dividing q, so |R|<=log q.
Another finite Parseval, now over all reduced a, gives
  sum_a^* |sum_chi c_chi chi(a)E_chi(beta)|^2
    =phi(q) sum_chi |c_chi|^2 |E_chi(beta)|^2.
Integrating and summing over q yields
  sum_(q<=Q) sum_a^* integral_{-w_q}^{w_q}|E_{a,q}|^2
    << L^4 sum_(q<=Q) phi(q)(Q/q+Q^2/q^2)
       + sum_(q<=Q) phi(q) w_q log^2(2q)
    << Q^2 log(2Q) L^4.
This is the improvement over the earlier pointwise Q^3 bound.

The corresponding main-function squared norm over the arcs is at
most N*sum_(q<=Q)1/phi(q) << N log(2Q). The logarithmic estimate
follows from
 q/phi(q)=sum_(d|q) mu(d)^2/phi(d)
and the convergent product sum_d mu(d)^2/(d*phi(d))
=product_p(1+1/(p(p-1))).
Since |cos(4*pi*alpha)|<=1, Cauchy-Schwarz proves
  |M_N - Mhat_N(Q)|
   << sqrt(N)*Q*log(2Q)*L^2 + Q^2*log(2Q)*L^4.       (A)
M_N is the actual signed integral on the major arcs and its explicit
finite prime-independent model is
  Mhat_N(Q)=sum_(q<=Q) a_q I_N(q,Q),
  a_q=mu(q)^2 c_q(2)/phi(q)^2,
  I_N(q,Q)=integral_{|beta|<=Q/(qN)}
                  |V_N(beta)|^2 cos(4*pi*beta)d beta.
The sine terms vanish by symmetry. c_q(2) is the Ramanujan sum.
The same error bound (A) holds with any even weight in [0,1]
supported in these arcs, in both the actual integral and the model.

## 2. Existing hard quarter-scale arcs: exponent 3/4

For N>=2 the full-circle integral of the V_N kernel is N-2.
The elementary Dirichlet kernel bound gives
  I_N(q,Q)=N-2+O(qN/Q).
The coefficients a_q are supported on squarefree integers,
|c_q(2)|<=2 there, and 1/phi(q)<<_eta q^(-1+eta).
For every eta>0 small enough, their absolute weighted sum and
tail therefore give
  Mhat_N(Q)=S(2) N+O_eta(N Q^(-1+eta)+1).
Combining this with (A), Q=floor(N^(1/4)) balances the two power
terms N/Q and sqrt(N) Q. For every eta>0,
  M_N = S(2)N+O_eta(N^(3/4+eta)).
The former exponent 7/8 is unnecessary. The exact existing
quarter-scale arc definitions need not change.

If for some epsilon>0,
  limsup (B_N+S(2)N)/N^(3/4+epsilon)>0,
then choose eta<epsilon and use C_N=M_N+B_N: C_N grows
at least as c*N^(3/4+epsilon) on a cofinal subsequence.
TPC and the previously passed HVR/HXY/GP/GGH consequences follow.
The positive limsup is enough, not necessarily +infinity.
For a genuinely sublinear target take 0<epsilon<1/4.
This is a sufficient input, not a necessary consequence of TPC.

## 3. Additional RH cancellation in the singular series

This step uses ordinary RH as well as the character estimate.
Let b_q=q^2*a_q. Then b is multiplicative, with
  b_2=4, b_p=-p^2/(p-1)^2 for odd primes,
  b_(p^k)=0 for k>=2.
Write b=mu*h by the exact Euler factor identity:
  h(1)=1, h(p^k)=1+b_p for every k>=1, h multiplicative.
Indeed (mu*h)(p)=b_p, and (mu*h)(p^k)=0 for k>=2.
For odd p, 1+b_p=-(2p-1)/(p-1)^2=O(1/p);
for p=2 it is 5. Thus for every sigma>0,
  sum_n |h(n)|/n^sigma < infinity.
Classical RH implies the Mertens estimate
  sum_(n<=x) mu(n) <<_eta x^(1/2+eta)
for every eta>0 (Titchmarsh, The Theory of the Riemann Zeta-Function,
Theorem 14.25; see also
https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/on-a-mertenstype-conjecture-for-number-fields/B01C7628DF4D57CAE8410901FD6A9321 ).
Convolving and using absolute convergence of the h-series shows
  sum_(q<=x) b_q <<_eta x^(1/2+eta).
Partial summation therefore gives, for 0<eta<1/2,
  sum_(q>x) a_q = O_eta(x^(-3/2+eta)),
  sum_(q>x) q*a_q = O_eta(x^(-1/2+eta)).
In addition, sum_q q*a_q=0. Indeed the b Dirichlet series equals
H(s)/zeta(s) for s>1. H(s)=sum_n h(n)n^(-s) is continuous at 1.
The partial-summation bound gives continuous extension of the b
series to s=1 from above, and 1/zeta(s)->0.
This gives a signed cancellation of the first-order truncation
error. It does NOT prove a signed minor-arc estimate.

## 4. Optional smooth arcs: exponent 7/10

For this separate route fix an even C-infinity function w with
0<=w<=1, w(v)=1 for |v|<=1/2, w(v)=0 for |v|>=1. Define the
major weight on the circle by summing w(qN beta/Q) over the disjoint
rational arcs. It lies in [0,1]. Let M_N^w be the resulting weighted
major integral and B_N^w the complement weighted by one minus that
weight. The partition identity C_N=M_N^w+B_N^w holds exactly.
This is a new smoothed decomposition, not the previously frozen hard
arc definition in Lean. Bound (A) applies with the same constants.

Put f(v)=(1-w(v))/v^2 for v>0 and f(0)=0. It is smooth, vanishes
near zero, and all its derivatives are integrable. Let
  K=integral_0^infty f(v)dv,
  F(y)=integral_0^infty f(v)cos(2*pi*y*v)dv.
The difference between cos(4*pi*beta)/sin^2(pi*beta) and
1/(pi^2*beta^2) is uniformly bounded on (0,1/2]. Since
|V_N(beta)|^2=sin^2(pi*N*beta)/sin^2(pi*beta), extension of the
approximating beta-integral to infinity costs O(1), uniformly in
q<=Q. The omitted smooth main-function integral is exactly, up to
that uniform O(1),
  N-2-I_N^w(q,Q)
    = (N*q/(pi^2*Q)) [K-F(Q/q)] + O(1).
This follows by substituting v=qN*beta/Q and using
2 sin^2(pi*x)=1-cos(2*pi*x).

Two integrations by parts give |F(y)|<<y^(-2) for y>=1.
The twice-integrated formula may be differentiated because
v*f''(v) is integrable; this gives |F'(y)|<<y^(-2) for y>=1.
For G(x)=x*F(Q/x) on 1<=x<=Q,
  |G(1)|<<Q^(-2), |G'(x)|<<x/Q.
The signed tail bound in Section 3 and summation by parts yield
  |sum_(q<=Q) a_q*G(q)|
    <<_eta Q^(-2)+integral_1^Q (x/Q)x^(-3/2+eta) dx
    <<_eta Q^(-1/2+eta).
The K-term has the same bound after multiplication by N/Q,
because sum_(q<=Q) q*a_q=O_eta(Q^(-1/2+eta)).
Including the truncation of sum a_q and the bounded comparison error
thus gives
  Mhat_N^w(Q)=S(2)N+O_eta(N Q^(-3/2+eta)+1).
Together with (A), balance N Q^(-3/2) with sqrt(N) Q:
  Q=floor(N^(1/5)),
  M_N^w=S(2)N+O_eta(N^(7/10+eta)).
All arcs are disjoint for large N. Accordingly
  limsup (B_N^w+S(2)N)/N^(7/10+epsilon)>0
for some 0<epsilon<3/10 suffices for TPC. This is a smaller error
scale for a different complementary arc integral. No implication
between the different sublinear margin predicates is claimed.

## 5. Exact centering: square-root-scale receiving frontier

Instead of replacing the finite model Mhat_N(Q) by its leading
S(2)N term, keep it exact. It involves only q<=Q, Ramanujan
coefficients, and the explicit V_N kernel, not prime correlation
data. Choose Q=max(1,floor(log N)). For large N, 2Q^2<N.
Then (A) implies
  M_N-Mhat_N(Q)
    = O(sqrt(N) log^3(2N) log(2+log N))
    = O(sqrt(N) log^4(2N)).
The same hard-arc partition identity still holds:
  C_N=B_N+Mhat_N(Q)+(M_N-Mhat_N(Q)).
For every fixed 0<epsilon<1/2 the error is o(N^(1/2+epsilon)).
It follows that the new proposed conditional sufficient criterion is
  AHVRPNT_TPC_SQUARE_ROOT_CENTERED_MARGIN:
    exists epsilon in (0,1/2),
      limsup (B_N+Mhat_N(Q))/N^(1/2+epsilon)>0.
Under actual primitive GRH coverage and exact readout this suffices
for TPC, with no signed singular-series tail assumption needed.
Alternatively limsup of the centered numerator divided by
sqrt(N)log^4(2N) equal to +infinity also suffices.

Although Mhat_N(Q)/N -> S(2), its exact lower-order corrections
matter at the square-root scale. Do NOT substitute S(2)N for it
in this criterion. With logarithmic Q, the truncation correction
may be much larger than sqrt(N). This is a different arc geometry
and centering, not an automatic implication between arbitrary
sublinear margins. The previous positive linear correlation
condition suffices for this new criterion under GRH.

Under failure of TPC, C_N is bounded, so the exact-centered
residual must instead be O(sqrt(N)log^4(2N)). The remaining research
obligation is to show a cofinal positive residual beyond that
classical error scale using genuine two-point information.
AHVRPNT's pointwise fixed-test reconstruction does not give
this estimate by itself. None of these sufficient margins is
asserted to follow from RH, GRH, QQRH, or AHVRPNT.

No new Lean axiom or submission. Preserve SignedMinorArcAdmitted
and its request and all prior native receipts.
