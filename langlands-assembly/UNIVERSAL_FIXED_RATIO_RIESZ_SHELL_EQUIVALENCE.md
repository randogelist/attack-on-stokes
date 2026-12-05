# Universal fixed-ratio Riesz shell equivalence

Classification: B-Tier mathematical derivation on the actual analytic
realization. Continue
UNIVERSAL_RIESZ_SPECTRAL_DEFECT_AND_TWO_CUTOFF_RESIDUE.md
(a81161066505830e5d1ad38879546e118c4d1482), retaining its hypotheses,
including dual arithmetic realization, exact completion-zero identification,
the finite known pole corrections, and the standard completion-factor
growth conditions. The selected moving-boundary
UNIVERSAL_SHARP_CUTOFF_EXPONENTIAL_DECAY_R3 is unchanged.
No Lean verification, project-goal change, provider-pin adoption,
new research axiom, or evidence promotion is made.

## 1. Literal finite shells

Retain the actual Riesz statistic R_lambda(x), the polynomial reciprocal
of K3(s)=6/[s(s+1)(s+2)(s+3)], and the finite entire response
  D_lambda,X^(3)(s)=K3(s)^(-1) integral_1^X R_lambda(u)u^(-s-1)du.
The earlier note derives the following estimates on the retained analytic
realization:
  Rpair(x)=O_(lambda,eps)(x^(1/2+Delta_lambda+eps)) for every eps>0,
  R_lambda(x)=O_lambda(sqrt(x)) under RH for lambda,
where Rpair=R_lambda+R_dual, and
  Delta_lambda=sup_(Xi_lambda(rho)=0)|Re(rho)-1/2|,
with empty supremum zero. The same second bound holds for the dual under
RH for lambda. Delta is finite by far-right zero-freeness and reflection.
The paired corrected infinite Dpair has a genuine pole at each
off-critical zero oriented to the right half-plane, because the
completion corrections have no poles there, and zero multiplicities
add rather than cancel. These are the earlier on-paper inputs, not
newly verified Lean results.

Fix any integer h>=2 and put L=log h. For real y>=log 2 use either
  b(y)=y^(-1/2) (the original moving-abscissa rule), or b(y)=0
  (fixed-boundary rule, valid since every finite response is entire).
Set s(y)=1/2+b(y), x=exp(y), and define the literal finite shell
  W_(lambda,h,b)(x)=K3(s(y))*exp(y*b(y))*
                  [D_lambda,hx^(3)(s(y))-D_lambda,x^(3)(s(y))].
Both finite responses are evaluated at the SAME s(y), not the separate
moving abscissae for x and hx. The expression is finite, including at a
central zero; the infinite meromorphic logarithmic derivative never
enters its definition. Under the moving rule exp(y*b(y))=exp(sqrt(log x)).
For the selected integer-only formulation x=N, both cutoffs N and hN
are integers. Define the paired shell Wpair=W_lambda+W_dual.

In logarithmic coordinates write r(y)=exp(-y/2) Rpair(exp y).
The exact change of variables gives
  w(y):=Wpair(exp y)=integral_0^L r(y+v) exp(-b(y)*v) dv.    (1)
The unpaired identity is identical with the corresponding r_lambda.
In particular under RH, r is bounded, so the normalized shell is
bounded under either rule. For t in a fixed bounded real interval the
same estimate applies when s(y) is replaced by s(y)+it, since the
additional oscillation has modulus one and K3^-1 is bounded on that
compact moving segment. The moving two-cutoff difference itself is
then O_(lambda,h,T)(exp(-sqrt(log x))) uniformly on that interval.
This is a fixed-ratio finite difference estimate, NOT a claim that the
logarithmic factor can be removed from the previous single-cutoff
error relative to D_lambda,infty.

## 2. Exact horizontal exponent of the paired shell

We prove without RH, under the retained analytic realization,
  Delta_lambda =
    limsup_(y->infty) log(1+|w(y)|)/y.                      (2)
The upper bound follows directly from (1) and the earlier Rpair bound:
|r(y)|<=C_eps exp((Delta+eps)y) for y>=0, and L is fixed.

For the converse let ell be the nonnegative limsup in (2), and
take d>ell, ell<p<d. Then |w(y)|<=C exp(p*y) for all sufficiently
large y. The continuous Riesz statistic gives a continuously
differentiable primitive G(y)=integral_0^y r(v)dv.
Integration by parts in (1) yields exactly
  w(y)=exp(-b(y)*L) G(y+L)-G(y)
       +b(y) integral_0^L G(y+v) exp(-b(y)*v)dv.
Let H(Y)=sup_(0<=v<=Y) |G(v)| exp(-d*v). For large y, b(y)<d.
Solving the identity for G(y+L) and multiplying by exp(-d(y+L))
gives
  |G(y+L)| exp(-d(y+L))
   <= exp(-(d-b(y))*L) exp(-d*y)|w(y)|
      +alpha(y) H(y+L),
where
  alpha(y)=exp(-(d-b(y))*L)
       + b(y)/(d-b(y)) * (1-exp(-(d-b(y))*L)).
For both selected rules b(y)->0. Thus alpha(y)->exp(-dL)<1.
Choose alpha_*<1 bounding alpha(y) from above for all sufficiently
large y. The first term is bounded because p<d. Taking the supremum
over y+L<=Y and retaining the finite initial compact interval gives
  H(Y)<=max(H(Y0), C+alpha_* H(Y)).
Consequently H is bounded uniformly in Y, and G(y)=O(exp(dy)).

On a sufficiently far-right line the original Mellin identity gives
  K3(s) Dpair(s)=integral_0^infty r(v) exp(-(s-1/2)*v)dv
               =(s-1/2) integral_0^infty G(v) exp(-(s-1/2)*v)dv.
The last expression is holomorphic in Re(s)>1/2+d by the derived
growth bound. Dividing by K3 is harmless there (its inverse is a
polynomial); uniqueness of continuation excludes every genuine
right-side pole there. Dual pairing implies Delta<=d. Let d decrease
to ell to obtain (2).
For the fixed-boundary rule the proof is especially simple:
w(y)=G(y+L)-G(y), and the absorption coefficient is exactly exp(-dL).

## 3. Integer cutoffs preserve the exact exponent

The previous moving-boundary growth derivation used real cutoffs.
Here the fixed-length shell admits a precise sampling argument.

Although r need only be continuous, changing variables in (1) to
the interval [y,y+L] and differentiating the endpoints and its
smooth exponential weight gives
  w'(y)=exp(-b(y)*L) r(y+L)-r(y)
        +b(y) w(y)
        -b'(y) integral_0^L v*r(y+v)*exp(-b(y)*v)dv.
For y>=log 2, both b and b' are bounded for either selected rule.
Thus |w'(y)|<=C_eps exp((Delta+eps)y).
For x=exp y and n=floor x>=2,
  0<=y-log n<=C exp(-y).
The mean value/integral estimate gives
  |w(y)-w(log n)|<=C_eps exp((Delta+eps-1)y).             (3)
This also holds for complex r by integrating the derivative.

Let ell_int=limsup_(n->infty) log(1+|w(log n)|)/log n.
The real upper bound implies ell_int<=Delta. If Delta>0, (3),
with any eps in (0,1), and the inequality
1+|w(y)|<=1+|w(log n)|+|w(y)-w(log n)|
give
  Delta<=max(ell_int, max(0,Delta+eps-1)).
The second entry is strictly smaller than Delta, forcing
ell_int>=Delta. If Delta=0 both rates are zero by their nonnegativity
and the upper bound. Hence
  Delta_lambda =
    limsup_(N->infty) log(1+|Wpair_(h,b)(N)|)/log N.       (4)
The polynomial factor K3(s(log N)) has a finite nonzero limit,
so the same rate identity holds if that factor is omitted.

It follows that for the actual family and its covered duals:
  UNIVERSAL_RH_PLUS
  iff for every lambda the paired moving shell Wpair_(2,b) is
      bounded on integer N>=2
  iff for every lambda and eps>0 Wpair_(2,b)(N)=O(N^eps)
  iff for every lambda the paired fixed-boundary shell Wpair_(2,0)
      is bounded on integer N>=2.
One may instead quantify the unpaired shells over the entire
dual-covered family: their boundedness implies paired boundedness,
and URH gives each unpaired bound directly. If only a datum and its
arithmetic dual realization are supplied, not universal dual-family
coverage, use the paired formula. In particular with such coverage,
the unpaired moving condition is exactly
  forall lambda, sup_(N>=2) exp(sqrt(log N)) *
    |D_lambda,2N^(3)(s_N(0))-D_lambda,N^(3)(s_N(0))|<infinity.
There is no infinite-response input, uniform height condition, or
logarithmic prefactor in this equivalent conjecture.

Important: integer N ranges over ALL sufficiently large integers.
Using only N=2^k is a different sampling condition; no equivalence
is asserted for that sparse sampling, where frequency aliasing can
occur. The cutoff ratio 2 is fixed independently of the zeros.

## 4. Logarithmic Hilbert energy detects the same spectral defect

For either rule define the actual finite integer energy
  E_lambda(N)=sum_(n=2)^N |Wpair_(h,b)(n)|^2/n.
Then
  Delta_lambda =
    limsup_(N->infty) log(1+E_lambda(N))/(2 log N).       (5)
For Delta=0 the upper bound from (1) gives rate zero; in fact
under RH bounded Wpair gives E_lambda(N)=O(log N).
For general Delta, (1) gives the upper exponent Delta, by summing
the bound C_eps n^(2(Delta+eps)-1).

For the lower bound assume Delta>0, and choose
0<eps<min(Delta/4,1/8). Equation (2) gives arbitrarily large y_j
with |w(y_j)|>=exp((Delta-eps)y_j) (use the limsup with eps/2).
On [y_j,y_j+1] the derivative bound in Section 3 is at most
C' exp((Delta+eps)y_j). Choose c>0 sufficiently small and
delta_j=c exp(-2eps*y_j)<=1. For y in [y_j,y_j+delta_j],
  |w(y)|>= (1/2) exp((Delta-eps)y_j).
The interval [exp(y_j),exp(y_j+delta_j)] contains at least
(1/2)exp(y_j)delta_j integers for large j, since 2eps<1.
The sum of their reciprocal weights is at least a constant
times delta_j. At N_j=floor(exp(y_j+delta_j)),
  E_lambda(N_j)>=c' exp((2Delta-4eps)y_j).
Since log N_j/y_j->1, this gives the lower rate Delta-2eps.
Let eps->0. This proves (5) without any assumption of a positive
density of pointwise peaks.

Consequently URH is equivalent to logarithmically averaged
Hilbert-energy boundedness of the literal paired arithmetic shells:
  forall lambda, sup_(N>=2) E_lambda(N)/log N<infinity.
It is also equivalent to their zero power-growth exponent (5).
This is a direct arithmetic Hilbert-space criterion rather than
the previous coefficient-weighted-l2 representation.

Combining with the prior sequential anchor limits,
  Delta_lambda
    = limsup_N log(1+|Wpair(N)|)/log N
    = limsup_N log(1+E_lambda(N))/(2 log N)
    = lim_(a->infty) (a/2) log Gamma_C(lambda;a),
  Delta_lambda^2
    = lim_(a->infty) (a^2/2)(Gamma_B(lambda;a)-1).
The anchor-dependent coefficient limsups are still taken first at
each fixed regular arithmetic anchor a.

## 5. Under URH, two fixed ratios recover the zero ordinates

This part uses the prior absolutely summable Riesz residue formula
under RH for an individual datum lambda, not the paired response.
Write s_tau=1/2+i*tau, and
  a_tau=K3(s_tau)[Res_(s=s_tau) A_lambda(s)-ord_(s_tau) Xi_lambda].
The set of nonzero coefficients is discrete, and sum_tau |a_tau| is
finite by the earlier contour proof. At critical points where a known
completion-factor residue cancels the zero pole, a_tau is zero.
Finitely many crossed poles strictly left of the line and the shifted
vertical integral contribute O(exp(-eta*y)) for some eta>0.
Thus
  exp(-y/2) R_lambda(exp y)
     =sum_tau a_tau exp(i*tau*y)+O(exp(-eta*y)).
The coefficients here are grouped by distinct real ordinates;
they incorporate all multiplicities and known-factor corrections.

For the unpaired W_lambda shell at t=0 define
  h_L(tau)=integral_0^L exp(i*tau*v)dv
          =(exp(i*tau*L)-1)/(i*tau) for tau!=0,
          =L for tau=0.
Using (1), the absolute coefficient sum, fixed L, and b(y)->0,
we obtain the uniform-in-y asymptotic as y->infty
  W_lambda(exp y)=sum_tau a_tau h_L(tau) exp(i*tau*y)
                         +O(b(y)+exp(-eta*y)).
The limit signal is a uniformly convergent trigonometric series.
The O term follows from |exp(-b*v)-1|<=b*v on the fixed interval.
It is zero in its b part for the fixed-boundary rule.

For each real tau and h>=2, define the integer logarithmic Fourier
average from the actual finite responses:
  B_(lambda,h)(tau)=lim_(N->infty) (1/log N)
        sum_(n=2)^N [W_(lambda,h,b)(n)*n^(-i*tau)]/n.
Under RH it exists and equals a_tau*h_(log h)(tau), with a_tau=0
when no pole is present. Indeed for each fixed frequency nu,
  (1/log N) sum_(n=2)^N n^(i*nu-1) -> 1 if nu=0, 0 otherwise.
Comparison with the integral has bounded error for each fixed nu,
since the derivative is bounded by |i*nu-1| x^-2; the integral is
bounded when nu!=0. Absolute summability of the trigonometric
coefficients justifies taking the limit through their sum, using
the uniform bound (1/log N) sum 1/n. The shell o(1) error has
vanishing logarithmic mean.

The two choices h=2 and h=3 eliminate blind frequencies:
  |h_(log 2)(tau)|^2+|h_(log 3)(tau)|^2>0 for every real tau.
At tau=0 both are nonzero. Otherwise a simultaneous zero would
give tau log 2 and tau log 3 both nonzero integer multiples of 2pi,
contradicting irrationality of log 2/log 3 (unique prime factorization).
Therefore the explicit pointwise spectral readout is
  a_tau =
   [conj(h_(log 2)(tau)) B_(lambda,2)(tau)
      +conj(h_(log 3)(tau)) B_(lambda,3)(tau)]
    /[|h_(log 2)(tau)|^2+|h_(log 3)(tau)|^2],
  ord_(s_tau) Xi_lambda = Res_(s=s_tau) A_lambda(s)
                           -a_tau/K3(s_tau).
K3(s_tau) is finite and nonzero. The known-factor residue is
explicit and must not be discarded. The pointwise identity includes
central zeros. It requires only the scalar arithmetic shells
evaluated at t=0, not prime responses at the zero ordinates.
No uniform lower bound on the two-channel denominator at large
height is asserted, and the multiplicity readout is not claimed
without RH.

In addition, under RH the log-averaged unpaired Hilbert energy has
the exact mean-square value
  lim_N (1/log N) sum_(n=2)^N |W_(lambda,h,b)(n)|^2/n
       =sum_tau |a_tau*h_(log h)(tau)|^2.
This follows by expanding the absolutely convergent double series
and the same logarithmic Fourier orthogonality. It holds for a
paired signal too, with its correctly added residue coefficients.
This is a scalar AHVRPNT-style arithmetic spectral readout with
an explicit Plancherel energy. It is not a new unconditional proof
of the standing AHVRPNT sharp-cutoff hypothesis.

## 6. Proposed endpoints

  UNIVERSAL_RIESZ_FIXED_RATIO_SHELL_GROWTH
      exact horizontal exponent (4).
  UNIVERSAL_RIESZ_TWO_CUTOFF_BOUNDEDNESS_EQUIVALENCE
      integer-only bounded-shell characterization of URH.
  UNIVERSAL_RIESZ_LOG_HILBERT_ENERGY_EQUIVALENCE
      exact energy exponent (5) and averaged boundedness.
  UNIVERSAL_RIESZ_TWO_CHANNEL_LOG_FOURIER_READOUT
      pointwise multiplicity and mean-square identity under URH.

These are equivalent representations or quantitative consequences on
the actual analytic family realization. They neither establish that
the arithmetic boundedness condition holds nor supply the realization
for the abstract universal zero predicate. No local or remote Lean
execution was undertaken, and the frozen research target and workflow
pin remain unchanged.
