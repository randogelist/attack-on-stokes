# KINGS_MONTGOMERY_STRONG_ELI_OBSTRUCTION

Branch: main. B-Tier analytical diagnostic, not native-verified.
Exact mathematical donor and publication base:
2ac86852a8e2b9002059d730eee2d342da975652 (Li_105--Li_109).
Workflow authority observed at workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no provider pin adoption, compiler assignment or execution.
Scope: Li_110--Li_115, additive to Links; the original Montgomery
ordinary-zeta target and the King, Royal Court, Master, URH and frozen
project-goal targets are unchanged.

## Scope and theorem

This is an abstract spectral obstruction theorem. It does NOT prove
or disprove Montgomery's conjecture for the genuine Riemann zeta
function, and it does NOT decide whether the actual zeta Euler product
together with ELI implies the conjectured upper bound.

For any locally finite reference sequence of positive ordinates
a_n>=2, tending to infinity (labels may count multiplicity), with
    N_a(T)=T/(2 pi) log(T/(2 pi))-T/(2 pi)+O(log(2+T)),
construct a distinct positive spectrum lambda_n with:
  (i) |lambda_n-a_n| <= (1+a_n)^(-2)/100;
  (ii) the same Riemann--von Mangoldt counting asymptotic;
  (iii) rational LI and, for every eps>0, the strong separation
      |sum_(lambda_n<=T) k_n lambda_n|
      >= C_eps exp(-(1+eps) T(log T)^2/(2 pi))
      for every T>=2 and nonzero integer vector with |k_n|<=N_lambda(T);
  (iv) preservation, up to o(1), of each fixed-order microscopic
      correlation statistic of the reference sequence with compact
      Lipschitz tests, as precisely defined in Li_112;
  (v) divergent normalized positive and negative essential extrema
      of E_lambda(t)=-2 Re sum exp(i lambda_n t)/(1/2+i lambda_n):
      essential limsup E_lambda(t)/(log log t)^2=+infinity,
      essential liminf E_lambda(t)/(log log t)^2=-infinity;
  (vi) failure of the local moment and truncated-variance providers
      of Li_106 on their actual dyadic grid;
  (vii) the expected independent-phase limiting distribution and its
      sharp double-exponential logarithmic tail scale;
  (viii) a real, reflected entire completion of order one with
      all zeros on the critical line and positive real logarithmic
      derivative on the open right half-plane.

The separation in (iii) is the stronger heuristic condition
(1.3) proposed by Y. Lamzouri, An effective Linear Independence
Conjecture for the zeros of the Riemann zeta function and applications,
arXiv:2311.04860v2, https://arxiv.org/html/2311.04860v2 .
It implies his ELI Conjecture 1.1, equation (1.2).
Lamzouri's lower-extremum theorem concerns actual zeta zeros.
N. Ng, Prime Number Error Terms, arXiv:2505.11295,
https://arxiv.org/html/2505.11295v1 , introduction and Section 8,
discusses the missing upper bound and the uniformity needed to go
from a limiting distribution to a maximal error. The construction
below establishes insufficiency of the specified ABSTRACT spectral
properties, even if they are all imposed simultaneously. No literature
priority claim is made. Local correlation transport is conditional
on whatever statistics the reference spectrum actually has; no
unproved reference pair-correlation or GUE limit is asserted true.

## Li_110 -- independently jittered phase-aligned spectrum

Write F(T)=T log(T/(2 pi))/(2 pi)-T/(2 pi). The reference
counting hypothesis implies the usual unit count
N_a(u+1)-N_a(u)=O(log(2+u)). A reference can for example be
the quantiles of F at sufficiently large heights, or the
actual zeta ordinates counted with multiplicity.
Fix the deterministic perturbation radius
    d_n=1/[100(1+a_n)^2].
Choose H_0 sufficiently large and H_j recursively by
H_j=H_(j-1)^(j+2) for integers j>=1. Thus
log H_(j-1)/log H_j ->0. Set t_j=H_j^4 and sigma_j=(-1)^j.

For each reference coordinate a_n in (H_(j-1),H_j] let
eta_n=1/log(2+a_n), and let A_n be the portion of the interval
[a_n-d_n,a_n+d_n] where
    sigma_j sin(t_j u)<=-cos(eta_n).
For the finitely many coordinates a_n<=H_0 let A_n be
the entire perturbation interval. The sets are measurable
finite unions of intervals with positive length.
Choose each lambda_n independently with the uniform distribution
on A_n, using the countable product probability space.

To check the density bound, note that for a_n<=H_j,
t_j d_n >= c H_j^2. The interval contains at least a constant
times t_j d_n complete periods of the phase, if H_0 is large.
In every complete period the allowed arc has angular length
2 eta_n. Hence |A_n| >= c d_n eta_n uniformly in n,j.
The density of lambda_n is at most
    C (1+a_n)^2 log(2+a_n).
The freedom to choose among all aligned subintervals is essential:
we do NOT select one tiny interval per frequency. These polynomial
density bounds are independent of the possibly enormous block times.

Each realization satisfies the perturbation bound and all the
prescribed alignments. If a count at height T changes, the reference
ordinate must be within one of T, which affects O(log(2+T)) labels.
Consequently
    N_lambda(T)=F(T)+O(log(2+T)),
and the corresponding unit count is O(log(2+T)).
The labeling need not remain in increasing order; it can be sorted
after construction. All finite integer combinations of distinct
labels are nonzero almost surely: condition on the other coordinates
and use the continuous density of one with nonzero coefficient.
A countable union shows rational LI, hence also distinctness, on
a probability-one event. We can in addition exclude equality of
any selected coordinate with any ordinate of the fixed actual
zeta spectrum, again by a countable union of null events. This
makes explicit that the constructed completion is not actual xi.

## Li_111 -- near-counting-scale effective linear independence

For integer m>=2 use the deterministic prefix
    J_m={n:a_n<=m+1}, M_m=|J_m|.
Every actual ordinate lambda_n<=m belongs to this prefix,
and N_lambda(m)<=M_m, regardless of the realization.
For a fixed nonzero integer vector k on J_m with |k_n|<=M_m,
condition on all coordinates except one index i with k_i!=0.
The event |sum k_n lambda_n|<delta restricts lambda_i to
an interval of length 2 delta/|k_i|. Its conditional
probability is at most C (m+2)^2 log(m+2) delta.
This argument uses a deterministic prefix and avoids any
conditioning on a randomly selected set of ordinates.

There are at most (2M_m+1)^(M_m) candidate vectors. From
the reference counting asymptotic,
    M_m log(2M_m+1)
       =(1/(2 pi)+o(1)) m(log m)^2.
For fixed rational eps0>0 set
    delta_m=exp(-(1+eps0)m(log m)^2/(2 pi)).
The union-bound probability that ANY candidate nonzero vector
has modulus less than delta_m is at most
    C (m+2)^2 log(m+2) (2M_m+1)^(M_m) delta_m,
which is summable in m by the displayed asymptotic.
The first Borel--Cantelli lemma shows that almost surely
all such combinations satisfy the lower bound for all
sufficiently large integer m. Take the intersection over
positive rational eps0 and the rational-LI event from Li_110.
This still has probability one.

Fix any real eps>0 and a rational 0<eps0<eps. For real T>=2
use m=ceil T and extend the coefficient vector by zeros.
The actual coefficients have |k_n|<=N_lambda(T)<=M_m.
For all sufficiently large T,
    (1+eps0)m(log m)^2 <= (1+eps)T(log T)^2.
Thus the bound with delta_m implies the desired inequality
with constant one for large real T. Below the threshold there
are only finitely many possible labels and bounded integer
coefficients; all nonzero sums have a positive minimum by LI.
Decreasing the constant if necessary proves
    |sum_(lambda_n<=T) k_n lambda_n|
       >= C_eps exp(-(1+eps)T(log T)^2/(2 pi))
for ALL real T>=2 and the indicated nonzero vectors.
This is the model analogue of Lamzouri's stronger equation
(1.3), not merely ELI equation (1.2). Because T(log T)^2
=o(T^(1+eps')) for every eps'>0, it implies ELI with possibly
different positive constants. No effectivity of the constants
or sampling algorithm for a certified realization is claimed.

Fix one realization in this probability-one event for all
remaining arguments. They are deterministic on that realization.
The construction is an unconditional existence proof for the
artificial spectral class; it has no RH hypothesis about zeta.

## Li_112 -- transport of fixed-order microscopic correlations

Let k>=2 be fixed. For f compactly supported and Lipschitz on
R^(k-1) define a normalized anchored microscopic statistic
for a sequence b_n by
    C_(b,k,f)(T) = [N_b(2T)-N_b(T)]^(-1)
       sum_(T<b_(i_1)<=2T, i_1,...,i_k distinct labels)
       f( ((log T)/(2 pi))(b_(i_2)-b_(i_1)), ...,
          ((log T)/(2 pi))(b_(i_k)-b_(i_1)) ).
All other labels are unrestricted positive ordinates, but
compact support of f makes the sum finite. The same label
convention is used for the reference, which may have repeated
values. The denominator is asymptotic to T log T/(2 pi).

Claim: C_(lambda,k,f)(T)-C_(a,k,f)(T)=o(1).
To prove it, compare using the common labels. Away from the
anchor boundaries at T,2T, any tuple contributing to either
sum has all ordinates comparable to T and all non-anchor
ordinates within O_f(1/log T) of the anchor (after enlarging
the interval by the O(T^(-2)) perturbation). There are
O(T log T) possible anchor labels, and O(log T) choices
for each remaining label by the unit-count estimate.
Thus the number of potentially nonzero tuple differences
is O_(k,f)(T(log T)^k). Each scaled argument changes
by O(T^(-2) log T). Lipschitz continuity therefore bounds
the difference of the normalized interior sums by
O_(k,f)(T^(-2)(log T)^k).
The anchors crossing the two boundaries number O(log T),
and the resulting tuple contribution after normalization
is O_(k,f)((log T)^(k-1)/T). The two denominators differ
by O(log T); the relative discrepancy O(1/T) times
the crude O((log T)^(k-1)) normalized bound gives
the same vanishing error. This proves the claim.

In particular, whenever the reference has a specified
microscopic pair-correlation limit for these tests, the model
has the same limit. The assertion holds for every fixed k,
simultaneously for the single chosen realization, since the
transport proof is deterministic. If the reference has the
usual fixed-order GUE correlation limits in this sense,
they are all preserved. We do not assume these unproved
properties of actual zeta zeros. This statement does not
cover growing k, noncompact growing-support tests or
long-range global phase statistics. Those are different
quantifiers from the fixed-order microscopic data.

## Li_113 -- infinite extrema and failure on the original moment grid

Use the positive even Schwartz kernel K with nonnegative
monotonically decreasing Fourier transform on [0,infinity),
supported in [-1,1], Khat(0)=1, from Li_105. For example K
is the normalized squared modulus of the inverse Fourier
transform of an even decreasing nonnegative smooth bump
supported in [-1/2,1/2]. Then 1-Khat(v)=O(v^2) near zero
and Khat(v)>0 for |v|<1. Use the Fourier convention of Li_105.

The real model series
    E_lambda(t)=-2 Re sum_n exp(i lambda_n t)/(1/2+i lambda_n)
is defined as the L2_loc limit of its height-truncated sums.
It converges in L2 on every unit interval, with uniform
bounds in the translate: group coefficients into unit
ordinate bins, whose absolute masses are
O(log(2+|l|)/(1+|l|)), and use the smooth-majorant Fourier
row-sum argument of Li_105. Explicitly the squared local
L2 tail above height T is O(log^2(2T)/T). This argument
does not use a zeta explicit formula.
In particular sup_A integral_A^(A+1)|E_lambda(t)|^2 dt<infinity.
Convolution with K_H(v)=H K(Hv) is well defined by this uniform
local bound and Schwartz decay, and gives exactly the finite sum
    Z_H(t)=-2 Re sum_(lambda_n<=H) Khat(lambda_n/H)
                            exp(i lambda_n t)/(1/2+i lambda_n).
Pass from finite sums using the uniform local L2 tail to justify
the convolution. The corresponding counting mass satisfies
    2 sum_(lambda_n<=H) Khat(lambda_n/H)/lambda_n
         =(log H)^2/(2 pi)+O(log(2H)),
by partial summation of the counting law and the estimate
1-Khat(v)=O(v^2). Replacement of
-2 Re exp(i lambda t)/(1/2+i lambda) by -2 sin(lambda t)/lambda
costs a bounded absolute sum of O(lambda^(-2)) terms.

At t=t_j all coordinates in the new reference block
(H_(j-1),H_j] have the prescribed sigma_j sign, with
sin alignment loss bounded by C/(log(2+H_(j-1)))^2.
Their total loss in the weighted mass is o((log H_j)^2).
The old reference block a_n<=H_(j-1) has total absolute
reciprocal mass O((log H_(j-1))^2)=o((log H_j)^2).
Any future reference label with lambda_n<=H_j is within
one of H_j and contributes at most O(log H_j/H_j) in total.
Hence the exact asymptotic at the chosen times is
    sigma_j Z_(H_j)(t_j)
             =(1/(2 pi)+o(1))(log H_j)^2.
Use the nonnegative probability kernel and the uniform local
L2 bound to show the contribution to this convolution from
|v|>1 is O_N(H_j^(-N)) for each fixed N: on successive unit
intervals apply Cauchy--Schwarz and the Schwartz kernel bound.
The essential supremum of sigma_j E_lambda on
[t_j-1,t_j+1] is therefore at least
(1/(2 pi)+o(1))(log H_j)^2. More explicitly, on a set of
positive measure within that interval the signed value
exceeds sigma_j Z_(H_j)(t_j)-1 for sufficiently large j,
otherwise the positive integral could not attain its value.
Since log t_j=4 log H_j, this proves both signs of excursions
at least (1/(32 pi)+o(1))(log t)^2 along suitable times, and
in particular the essential positive and negative extrema
after division by (log log t)^2 are +infinity and -infinity.
The ordinary limsup and liminf of any finite a.e. representative
also have these values. No unsmoothed explicit formula is
asserted for an actual arithmetic counting function.

There is an exact-grid obstruction to the Li_106 receiver.
Put X_j=exp(t_j), so the initial grid frequency of Li_105
is log log X_j=log t_j=4 log H_j. Choose a grid value
h=2^k log t_j in [H_j/8,H_j/4], possible for large j.
It lies below the Li_105 terminal frequency. The model
difference D_h=Z_(2h)-Z_h has nonnegative multiplier
w(v)=Khat(v/2)-Khat(v), supported in [-2,2] and O(v^2)
near zero. On [1,3/2] it is bounded below by a positive
constant. Thus the ordinates h<=lambda_n<=3h/2 contribute
>>log h with the prescribed sign sigma_j at t_j.
All other ordinates from the new block have the same sine
sign. The old ordinates contribute in absolute value
O((H_(j-1)+1)^2 log(2+H_(j-1))/h^2)=o(log h);
no future ordinates lie below 2h. The cosine-error sum is
bounded. Therefore |D_h(t_j)|>=c log h.
The actual counting estimate gives |D'_h|<=C h log(2h)
globally for this finite model polynomial. It follows that
|D_h|>=c' log h on an interval of length c''/h inside
[t_j-2,t_j+2]. For every fixed p>=1,
    integral_(t_j-2)^(t_j+2)|D_h(t)|^p dt
                           >>_p log^p(2h)/h.
For p>2 this contradicts the abstract analogue of
Li_106's sufficient local p-moment bound; the truncated
variance receiver also fails since these values exceed
its vanishing threshold. This does not refute either
provider for actual zeta. It proves that even the stronger
ELI condition, zero counting and the fixed-order local
correlations cannot alone force those moment estimates.

## Li_114 -- correct limiting distribution despite incorrect extrema

The above model also has the usual independent-phase
limiting distribution. Let Theta_n be independent uniform
angles on [0,2 pi], set b_n=2/sqrt(1/4+lambda_n^2), and
let S=sum_n b_n cos(Theta_n), a well-defined L2 random
variable since sum b_n^2<infinity. The tail of this series
is independent of each finite prefix and is symmetric.
For each fixed finite set of model frequencies, rational
LI implies time-equidistribution of their phases modulo
2 pi: every nontrivial integer Fourier character has
time average tending to zero, by integration of its
nonzero exponential frequency. A fixed phase offset from
the coefficient 1/(1/2+i lambda_n) does not affect the
uniform distribution. Thus the finite model error has the
corresponding finite independent-phase time limit.

For any bounded Lipschitz real test, passing to the full
series is justified by the uniform local L2 tail estimate
of Li_113. The error in the long-time averaged test is
O_f(log(2T)/sqrt T) after truncation at height T, independent
of the length of averaging once it exceeds one. The
independent-phase random series also converges in L2.
Let the time-averaging horizon tend to infinity first,
then T->infinity. This proves weak convergence of the
model time distribution to the law of S. This law has no
atoms, since one cosine summand has a continuous distribution
and is independent of the rest.

The limiting law has exactly the double-exponential scale
associated with Montgomery's constant. Write P(V)=P(S>V).
We prove
    lim_(V->infinity) log log(1/P(V))/sqrt V = sqrt(2 pi).
The negative tail is identical by symmetry.
For fixed 0<eta<1 and cutoff T=exp((1-eta)sqrt(2 pi V)),
the counting law gives sum_(lambda<=T) b_n
=(log T)^2/(2 pi)+O(log T). Thus S>V requires its
independent tail above T to exceed c_eta V for all large V.
For a uniform angle the exponential moment satisfies
    E exp(u cos Theta)=sum_(j>=0)(u^2/4)^j/(j!)^2
                      <=exp(u^2/4).
Consequently Chernoff's inequality and
sum_(lambda>T)b_n^2<<log(2T)/T bound
    P(V)<=exp(-c_eta V^2 T/log(2T)).
For the infinite tail the moment-generating estimate follows
from the finite independent product and Fatou along an a.s.
convergent subsequence of the L2 partial sums.
Taking log log gives lower limiting coefficient
(1-eta)sqrt(2 pi).

For the reverse inequality choose
T=exp((1+eta)sqrt(2 pi V)). Require every angle through T
to have cosine at least 1-d_eta, for fixed d_eta>0 small
enough that (1-d_eta)(1+eta)^2>1. The low sum then exceeds
V, and the event has probability p_eta^(N_lambda(T)) for
a fixed p_eta>0. The independent symmetric tail is nonnegative
with probability at least 1/2. Thus
    P(V)>=(1/2)p_eta^(N_lambda(T))
             >=exp(-C_eta T log(2T)).
This gives upper limiting coefficient (1+eta)sqrt(2 pi).
Let eta->0 to prove the displayed limit.
All these statements concern the limiting law of the
artificial spectrum; they do not prove any uniform rate
for its convergence in the growing-tail regime.
In particular the model simultaneously has the correct
double-exponential tail constant in the limiting
distribution and infinite normalized extremal excursions.
This makes the distributional-to-extremal uniformity
gap precise within an explicit abstract model.

## Li_115 -- entire completion, positive response and arithmetic boundary

Define for z in C
    Xi_lambda(z)=prod_n(1+z^2/lambda_n^2),
    F_lambda(s)=Xi_lambda(s-1/2).
The product converges locally uniformly because sum lambda_n^(-2)
is finite. The only zeros are the simple pairs +/-i lambda_n;
the tail is nonvanishing away from its listed zeros by absolute
convergence of the local logarithms. The entire function is
real under conjugation and even, so F_lambda(1-s)=F_lambda(s)
and every zero has Re s=1/2.

Its order is one. Indeed for |z|<=R the upper bound on the
logarithm of its maximum modulus is
sum_n log(1+R^2/lambda_n^2)=O(R log(2R)) by counting and
partial summation. The tail above R is bounded by
R^2 sum_(lambda>R)lambda^(-2)=O(R log R); the low part
uses N_lambda(R)log 2+2 integral_2^R N_lambda(u)du/u.
At positive real z=R, the first N_lambda(R) factors
are at least 2, yielding log Xi_lambda(R)>>R log R.
Together these establish exact order one.

The logarithmic derivative on Re z>0 is
    Xi_lambda'(z)/Xi_lambda(z)
        =sum_n 2z/(z^2+lambda_n^2)
        =sum_n [1/(z-i lambda_n)+1/(z+i lambda_n)].
The paired series is locally normally convergent there.
Every paired real part is positive; consequently the
model has the same positive-real right-half-plane
response type as Li_24. It also has the zero-measure
and Cayley zero-loss properties of a critical-line
order-one completed object. This is a statement about
the constructed entire function, NOT a proof of an
admissible Euler-product or automorphic L-function
realization. In particular it need not satisfy the
arithmetically normalized gamma factors and Euler
product used by the actual Links and Master sectors.

The exact missing arithmetic restriction can be illustrated
by the genuine zeta identity on Re s>1,
    xi'(s)/xi(s)
       =1/s+1/(s-1)-(log pi)/2+digamma(s/2)/2
                           -sum_n Lambda(n)n^(-s).
If F_lambda'/F_lambda were identified with this exact
function throughout Re s>1, their quotient with xi would
be constant there (both are zero-free there); analytic
uniqueness would force F_lambda to be a constant multiple
of actual xi on C. The realization was chosen to exclude
the actual zeta ordinates, so that identity is not available
for this model. This does not assert that the mere existence
of some Euler product plus spectral hypotheses suffices for
the desired upper envelope. It shows why the actual arithmetic
identification matters and must not be silently omitted.

Consequently, a proof of Montgomery's actual upper envelope
cannot be obtained solely from the abstract package consisting
of Riemann--von Mangoldt density, critical-line entire order-one
symmetry, positive-real logarithmic derivative, even Lamzouri's
stronger (1.3) separation, fixed-order microscopic correlation
limits and the correct independent-phase limiting tail, in
the generality proved above. The appropriate scope of the
obstruction is a countermodel to that abstract implication,
not to the actual zeta conjecture. The additional actual
prime/zero identity, or a quantitative arithmetic property
that goes beyond these spectral data, must be used.

## Remaining frontier and completion signal

The established on-paper result of this batch is the model
existence and its quantitative obstruction, including the
actual Li_106 grid, not a new sufficient upper bound.
Li_109's qualitative-LI diagnostic is preserved and strengthened.
No earlier missing provider is marked closed.
Ordinary RH, the weighted lower-extremum recurrence (or ELI)
and the actual zeta upper-envelope cancellation remain open.
Ng's question of whether ELI suffices in the genuine zeta
setting is not answered by this abstract construction.

KINGS_MONTGOMERY_STRONG_ELI_OBSTRUCTION_ESTABLISHED_B_TIER
is a scope-limited on-paper diagnostic signal, not conjecture
closure or Lean certification. No numerical realization was
sampled or certified. No Lean source, compiler assignment,
local Lean/Lake/kernel audit, request submission, polling,
native pass, final certification, database admission or
theorem-binary publication.

## Successor arithmetic rigidity chain

[Li_116–Li_120](MONTGOMERY_ARITHMETIC_RIGIDITY.md) preserves the genuine-reference classical Landau–Gonek estimate in the countermodel under RH, identifies its continuous arithmetic drift, and proves exact and quantitative monotonicity rigidity/stability. The comparison-spectrum and negative-variation providers remain open. No actual Montgomery proof or counterexample is asserted.
