# Universal Riesz--Bernstein--Cayley equivalence

Classification: B-Tier conditional mathematical derivation on an analytically
realized UniversalCompletedLFamily. No new Lean axiom, native execution,
provider-pin adoption, project-goal change, or evidence promotion.
The selected UNIVERSAL_SHARP_CUTOFF_EXPONENTIAL_DECAY_R3 target is unchanged.

## 1. Analytic realization and adaptive arithmetic anchor

For each admitted datum lambda assume an actual nonzero entire completion
Xi_lambda(s) of order <=1, with precisely its designated nontrivial zeros
(including central zeros). Assume its reflected completion is the completed
dual, up to a nonzero constant:
  Xi_lambda(1-s) = epsilon_lambda Xi_(lambda^vee)(s).
The family/realization supplies the corresponding dual arithmetic data.
A conjugate functional equation is accommodated by taking the holomorphic
conjugate-dual object. The identity includes both factors even for a
self-dual datum.

Write Xi_lambda=B_lambda L_lambda, with the actual completion factor,
and -L'_lambda/L_lambda = sum_(n>=2) Lambda_lambda(n)n^(-s) in a right
half-plane of absolute convergence. Use the same specified pole
corrections as in the Riesz-cutoff conjecture:
  D_lambda,infty(s) = -L'_lambda(s)/L_lambda(s)
                        - sum_j r_j/(s-kappa_j);
  A_lambda(s) = B'_lambda(s)/B_lambda(s)
                        - sum_j r_j/(s-kappa_j).
Thus Xi'_lambda/Xi_lambda=A_lambda-D_lambda,infty.
The corrections and all required local analytic identifications at the
arithmetic anchor must be actual data, not freely chosen response functions.
Assume these correction terms are a finite list as in the selected Riesz
realization. This note does not require the global gamma-growth estimate
used in the moving-boundary contour argument.

For the datum and dual choose a common real sigma0>1/2, larger than the
abscissae of absolute convergence and all Re(kappa_j), and far enough
right for the completion factors to be regular and nonzero. In particular
sum |Lambda_eta(n)| n^(-sigma0)<infinity for each eta in the ordered
pair (lambda,lambda^vee). There is no fixed exponent 5/4.

Recall the literal third-order Riesz statistic
  R_eta(x)=sum_(n<=x) Lambda_eta(n)(1-n/x)^3
           -sum_j r_j integral_1^x u^(kappa_j-1)(1-u/x)^3 du,
  K3(s)=6/[s(s+1)(s+2)(s+3)],
  D_eta,X^(3)(s)= K3(s)^(-1) integral_1^X R_eta(u)u^(-s-1)du.
The absolute-convergence assumptions and finite corrections give
|R_eta(x)|<=C_eta x^sigma0 for x>=1. The Mellin beta integral, followed
by absolute Fubini, gives D_eta,infty(s)=D_eta,infty^(3)(s) for
Re(s)>sigma0, with the latter defined by the infinite integral.
Consequently on any compact set with Re(s)>=sigma0+1 the tail is
O(X^(-1)). No RH input is used.

Choose a=a_lambda>0 so that 1/2+a/sqrt(2)>=sigma0+1, and set
  s_a(w)=1/2+a sqrt(1-w).
Use the branch with sqrt(1)=1. For |w|<=1/2,
Re sqrt(1-w)>=sqrt(1-Re(w))>=1/sqrt(2).
The entire compact image is within the required absolute-convergence
domain. All constants here may depend on the realized datum, dual and
anchor.

## 2. Squared pair, actual HVR moments, and arithmetic readout

Define the even pair by
  Theta_lambda(z^2)=Xi_lambda(1/2+z) Xi_lambda(1/2-z).
Its even entire power series defines an entire Theta of order <=1/2.
No central zero removal or knowledge of its order is needed. The zero
multiset of Theta is y_j=(rho_j-1/2)^2, with each zero rho_j of Xi
counted with its multiplicity (coinciding squares combine multiplicities).
In particular a central zero of order m gives a zero of Theta of order m,
not 2m. Hadamard genus-zero factorization gives
  Theta(y)=c y^m product_(y_j!=0)(1-y/y_j),
  Theta'(y)/Theta(y)=sum_j 1/(y-y_j).
The noncentral squared zeros have summable inverse absolute values.
The formula also covers a constant or polynomial Theta, including the
empty zero multiset. See the standard Hadamard product theory, e.g.
https://openmaths.org/courses/AG-LTF/support/NT-ZETA--NT-ZETA-05.html .

The selected anchor a satisfies Theta(a^2)!=0. For every zero put
  q_j=a^2/(a^2-y_j).
Then sum_j |q_j|<infinity, no q_j is zero, and if there are infinitely
many zeros their q_j tend to zero. The meromorphic generating function
at the anchor is
  J_lambda(w)=a^2 Theta'(a^2(1-w))/Theta(a^2(1-w))
             =sum_j q_j/(1-q_j w).
Near w=0 it has coefficients
  u_lambda,k=sum_j q_j^(k+1).
All local series exchanges are absolutely convergent. By the functional
equation and chain rule the same germ is
  J_lambda(w)=a/(2 sqrt(1-w)) *
       sum_(eta in ordered pair (lambda,lambda^vee))
       [A_eta(s_a(w))-D_eta,infty(s_a(w))].
Replacing each D_eta,infty by the literal D_eta,X^(3) defines the
finite arithmetic J_lambda,X and u_lambda,k^(X)=[w^k]J_lambda,X.
Neither finite definition requires the zero divisor.

The tail estimate of Section 1 implies uniformly on |w|=1/2
  |J_lambda,X(w)-J_lambda(w)|<=C_lambda/X.
Cauchy's estimate gives
  |u_lambda,k^(X)-u_lambda,k|<=C_lambda 2^k/X.             (1)
The anchor depends only on ordinary absolute convergence, not RH,
and adapts to arbitrary realized coefficient convergence abscissae.

## 3. A single finite Bernstein row with exact exponential tolerance

Use X_N=ceil(exp(4N)). For 0<=j<=N define
  B_(N,j)^(X_N)=choose(N,j) sum_(r=0)^(N-j)
                        (-1)^r choose(N-j,r) u_(j+r)^(X_N).
Write B_(N,j) for the corresponding exact moment cell.
By (1),
  |B_(N,j)^(X_N)-B_(N,j)|
       <= C_lambda X_N^(-1) choose(N,j) 2^j 3^(N-j).
Summing over the entire row gives the important uniform bound
  sum_j |B_(N,j)^(X_N)-B_(N,j)|
       <= C_lambda 5^N/X_N <= C_lambda theta^N,
  theta=5 exp(-4)<1.                                    (2)
In particular this is a simultaneous finite-row estimate, not an
unjustified exchange of cutoff and coefficient limits.

Define the real nonnegative finite cancellation defect
  E_lambda,N = sum_(j=0)^N
        (|B_(N,j)^(X_N)| - Re B_(N,j)^(X_N)).
Let V_lambda,N=sum_j |B_(N,j)| be the exact row variation.
The exact defect is E_lambda,N^*=V_lambda,N-Re(u_lambda,0),
since sum_j B_(N,j)=u_lambda,0 by the binomial identity. It is
nondecreasing: the exact Bernstein coarsening identity is
  B_(N,j)=[(N+1-j)/(N+1)] B_(N+1,j)
            + [(j+1)/(N+1)] B_(N+1,j+1).
All weights are nonnegative and each column of this coarsening
sums to one. Hence V_N<=V_(N+1). The argument works for complex
cells. The row mass remains exactly u_0.
By (2) and the reverse triangle inequality,
  |E_lambda,N-E_lambda,N^*|<=2C_lambda theta^N.            (3)
Do not claim monotonicity of the approximate diagonal rows.

If RH holds for lambda, all y_j<=0, hence all q_j in (0,1].
The measure sigma_lambda=sum_j q_j delta_(q_j) is finite positive
on [0,1]; its moments are u_lambda,k. Central zeros give atom mass
at 1. Every exact Bernstein cell is real nonnegative, so
E_lambda,N^*=0 and E_lambda,N<=2C_lambda theta^N.

Conversely, if liminf_N E_lambda,N=0, (3) and monotonicity force
E_lambda,N^*=0 for every N. Each exact summand |B|-Re B is
nonnegative, so each exact Bernstein cell is real nonnegative.
Taking j=N shows u_N real nonnegative. Taking N=k+r,j=k and
dividing by the binomial coefficient gives complete monotonicity
of the exact moments. The classical Hausdorff moment theorem
gives a finite positive measure sigma on [0,1] with those moments.
This includes the zero-mass case (then all moments are zero).
For Hausdorff's characterization see Liu--Pego,
https://arxiv.org/abs/1401.8052 .
The germ J(w) equals integral_[0,1] (1-qw)^(-1)d sigma(q),
holomorphic on C minus [1,infinity). Since the meromorphic
identity holds near zero and the slit plane is connected, J has
no poles there. Every y_j gives a genuine logarithmic-derivative
pole at w=1-y_j/a^2. The residue cannot vanish because the zero
multiplicity is positive. All such w therefore belong to
[1,infinity), i.e. every y_j<=0. This forces every rho_j to
have real part 1/2. No zero can disappear under even pairing.

Consequently, on the full analytically realized family:
  UNIVERSAL_RH_PLUS
  iff forall lambda, liminf_N E_lambda,N = 0
  iff forall lambda, exists C>=0, forall N,
                      E_lambda,N <= C (5 exp(-4))^N.
Proposed endpoint: UNIVERSAL_RIESZ_BERNSTEIN_EXPONENTIAL_CANCELLATION.
There is no RH premise inside the finite cancellation condition.
This is a new equivalent arithmetic conjecture, not a proof of
its satisfaction or a new definition of the earlier H_XY target.

This directly reuses the architecture (not an asserted native
adapter) in GrandRHHVRHausdorffConstruction.lean:
  bernsteinWeight, sum_bernsteinWeight_eq, bernsteinWeight_coarsening,
  rowVariation_monotone, all_rowVariation_eq_one_iff,
  realHausdorffMeasure_moment.
The existing real/probability lemmas need an actual complex and
finite-mass adapter. In the nonzero positive-mass case normalize
by u_0; handle u_0=0 separately. The existing stieltjes germ
continuation in GrandRHHVRGermContinuation.lean is another useful
receiver; its exact normalized inputs must be matched, not assumed.

## 4. Exact exponential growth of the Bernstein variation

For any positive regular anchor a (Theta(a^2)!=0), not necessarily
in the arithmetic half-plane, the exact row variation has a
geometric rate. Write z_j=rho_j-1/2, q_j=a^2/(a^2-z_j^2) and
  g_a(rho_j)=|q_j|+|1-q_j|
            =(a^2+|z_j|^2)/|a^2-z_j^2|.
This is at least one, with equality exactly for real q_j in [0,1]
(equivalently z_j purely imaginary). It is finite and bounded
over the zero multiset because q_j tend to zero.

For every row,
  B_(N,j)=choose(N,j) sum_l q_l^(j+1)(1-q_l)^(N-j),
  V_N<=sum_l |q_l| (|q_l|+|1-q_l|)^N.
Thus limsup V_N^(1/N)<=G_a:=sup_l g_a(rho_l) if zeros exist.
For the reverse inequality, fix a zero with g_a>1. Choose a unit
complex zeta so the terms 1-q and q*zeta align, giving
|1-q+q*zeta|=g_a>1. In particular zeta!=1. The Bernstein polynomial
  P_N(zeta)=sum_j B_(N,j) zeta^j
           =sum_l q_l(1-q_l+q_l*zeta)^N
satisfies |P_N(zeta)|<=V_N. For t near zero its generating
function is exactly
  sum_(N>=0) P_N(zeta)t^N
     =sum_l q_l/[1-t(1-q_l+q_l*zeta)].
The right-hand side is meromorphic on |t|<1: the only possible
accumulation of poles there would come from q_l->0, and these
poles instead tend to t=1. The remaining tails converge normally
on compact subsets away from the poles by sum |q_l|<infinity.
For zeta!=1 the affine map q->1-q+q*zeta is injective. Repeated
q values contribute the same nonzero residue with positive
integer multiplicity; distinct q values cannot cancel the pole.
Thus the chosen zero produces a genuine pole at
t=1/(1-q+q*zeta), of modulus 1/g_a<1.
Cauchy--Hadamard implies limsup V_N^(1/N)>=g_a.
Take the supremum over all such zeros. If all g_a=1 and at least
one zero exists, all q in (0,1] and V_N=u_0>0, giving rate 1.
Therefore the exact identity is
  limsup_(N->infty) V_lambda,N(a)^(1/N)
     =sup_(Xi_lambda(rho)=0) (a^2+|rho-1/2|^2)/
                                  |a^2-(rho-1/2)^2|.      (4)
When there are no zeros, the exact variation is zero and the
right side is assigned 0. For the arithmetic anchor of Section 1,
(2) gives |V_N^(X_N)-V_N|<=C theta^N. Hence the same rate identity
holds for the finite arithmetic variation whenever at least one
zero exists (the exact rate is >=1). In the empty-zero case the
finite rate is at most theta, not necessarily zero. In either
case URH is equivalent to all finite row-variation root rates <=1.
If an off-line zero exists, the finite cancellation defect has
the same limsup root rate >1, since subtracting Re(u_0) and adding
an exponentially small error cannot alter an exponential rate >1.

## 5. QQRH slope readout and Cayley geometry

Put z=rho-1/2=x+i gamma and w_a=(z-a)/(z+a), well defined at every
positive regular anchor. Then
  g_a(rho)= (|w_a|+|w_a|^(-1))/2
          = [1-(2a x/(a^2+|z|^2))^2]^(-1/2).
Thus the Bernstein growth factor detects the exact symmetrized
Cayley contraction defect. At a fixed anchor, g_a=1 iff x=0.
For z!=0, maximizing in a>0 gives
  sup_a g_a(rho)=|z|/|gamma|=sqrt(1+(x/gamma)^2),
with infinity for gamma=0,x!=0. The excluded positive anchors
where Theta(a^2)=0 are discrete, so sup over regular anchors gives
the same value by approximation. At z=0 the factor is identically 1.

The actual project family slope predicate in GrandRHEquivalences
excludes |gamma|<m|x|. Equation (4) consequently gives, for m>0,
  QQRH_lambda(m)
  iff forall positive regular a,
       limsup_N V_lambda,N(a)^(1/N)<=sqrt(1+m^(-2)).
Taking all or cofinally many positive slopes recovers RH. This
is a fixed-slope identity for the *exact analytic* rows. Formula
(2) is only a direct arithmetic readout at anchors to the right
of the absolute-convergence abscissa; arbitrary smaller anchors
would require analytic continuation or additional readout
infrastructure. Do not silently use the prime expansion at
those smaller anchors.

The new finite arithmetic cancellation endpoint is equivalent
to URH using the realization above, and the slope identity links
it directly to QQRH. It is equivalent to the previously selected
moving-boundary Riesz decay target only on a common realization
where its own forward contour bound, pole correspondence,
reflection and reverse Volterra argument are established.
The geometric row error alone is not that moving-boundary decay,
and neither is proved for an abstract UniversalCompletedLFamily
without the actual analytic providers.

All results in this note are on paper. No Lean test requested or
submitted; existing endpoint and research goal remain unchanged.
