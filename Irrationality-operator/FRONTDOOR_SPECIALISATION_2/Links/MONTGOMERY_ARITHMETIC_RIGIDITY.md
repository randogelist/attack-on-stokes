# KINGS_MONTGOMERY_ARITHMETIC_RIGIDITY

Branch: main. B-Tier analytical continuation; not native-verified.
Exact mathematical donor and publication base:
79a7a96ba730f13bde8e8e50780e37216faab094 (Li_110--Li_115).
Provider main observed at workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no provider pin adoption, compiler assignment or execution.
Scope: Li_116--Li_120, additive to Links; the selected ordinary-zeta
Montgomery conjecture, Master, King, Royal Court and frozen goal are unchanged.

## Scope

Assume ordinary RH explicitly when the reference sequence gamma_n is the
actual positive ordinate sequence of zeta, counted with multiplicity.
RH is not supplied by this batch. The reference has a positive least
ordinate and the classical counting and local counting estimates.
For a positive perturbed sequence lambda_n with the same labeling,
suppose sum_n |lambda_n-gamma_n|<infinity and that both sequences
have a positive lower bound. The Li_110 perturbation radii
    |lambda_n-gamma_n| <= 1/[100(1+gamma_n)^2]
are a particular case; the quantitative growth estimates below use
these radii where specified. The series of displacements is summable
by the unit-interval zero-counting estimate. Both sequences have the
same counting asymptotic and unit-count bound. These are comparison
results, not an assertion that the genuine zeta ordinates can be
reconstructed unconditionally from an approximate spectrum.

The principal new conclusions are:
  - The Li_110--Li_115 countermodel also preserves the classical
    uniform Landau--Gonek estimate with the ACTUAL Mangoldt main term,
    conditional on RH for its genuine reference.
  - No nontrivial summably perturbed spectrum has the same completion
    correction and an exact absolutely convergent log-derivative
    Dirichlet series, even with arbitrary coefficients.
  - Monotonicity of its reconstructed Chebyshev function already forces
    rigidity, because its extra continuous drift has a spectral gap.
  - A quantitative near-monotonicity condition is sufficient for
    stability of both normalized Montgomery extrema.
The comparison spectrum with a proved sharp extremal law and the
near-monotonicity bound for such a spectrum have NOT been supplied.
No actual new zero-free region or Montgomery proof is claimed.

## Li_116 -- Landau--Gonek transport to the actual-reference model

For x,T>1 let
    A_gamma(x,T)=sum_(0<gamma_n<=T) exp(i gamma_n log x)
and define A_lambda analogously. Compare using the common labels.
The labels crossing the cutoff T are O(log(2T)), since a crossing
requires a reference ordinate within a fixed bounded distance of T.
For the common labels the elementary bound
    |exp(i lambda_n t)-exp(i gamma_n t)|
            <= min(2, |t| |lambda_n-gamma_n|)
holds, t=log x. For the Li_110 radii, split at
R=sqrt(1+|t|). The low sum is O(R log(2R)) by counting, and the
high sum is O(|t| log(2R)/R) by the unit-count estimate and summing
a reciprocal square tail. Consequently
    |A_lambda(x,T)-A_gamma(x,T)|
       << log(2T)+sqrt(1+log x) log(2+log x)
uniformly for x,T>1. A direct alternative uses the weaker bound
|t| sum_n |lambda_n-gamma_n| for the common labels.

The classical Landau--Gonek formula (after division by sqrt x
under RH) gives
    A_gamma(x,T)=-T Lambda(x)/(2 pi sqrt x)
       +O(sqrt x log(2xT) log log(3x))
       +O((log x)/sqrt x * min(T,x/<x>))
       +O((log(2T))/sqrt x * min(T,1/log x)),
where Lambda(x)=0 unless x is a prime power, and <x> denotes
distance to the nearest prime power other than x. The exact
choice of convention for a tie does not affect the following
argument. For reference see S. M. Gonek, A Formula of Landau
and Mean Values of zeta(s), in Topics in Analytic Number Theory
(1985), Theorem 1,
https://www.sas.rochester.edu/mth/people/faculty/gonek-steve/assets/pdf/8-landau-form.pdf ;
also the normalized statement in Lemma 3.1 of
The uniform distribution modulo one of certain subsequences of
ordinates of zeros of the zeta function, Mathematical Proceedings
of the Cambridge Philosophical Society,
https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/uniform-distribution-modulo-one-of-certain-subsequences-of-ordinates-of-zeros-of-the-zeta-function/AE9B3C50EA00AB6BBDDB163E548B2132 .
Only the classical theorem is an external input here.

The first error term absorbs the displayed perturbation bound
uniformly for x,T>1: log log(3x) is bounded below by the positive
constant log log 3, log(2xT)>=log(2T), and sqrt x times this
logarithm dominates sqrt(1+log x) log(2+log x).
Hence A_lambda satisfies the SAME estimate, with the genuine
Lambda(x) and a possibly enlarged absolute error constant.
In particular fixed-x Landau asymptotics survive, even at prime
powers. This also preserves the stronger refined nearest-prime
main term of Ford--Zaharescu whenever its error includes
sqrt x log^2(2xT), by the same comparison; no such refinement is
needed for the present theorem.

Apply Li_110--Li_115 to the genuine reference sequence under RH.
All their conclusions persist, including strong ELI for the
constructed spectrum and divergent signed normalized essential
extrema. Thus the usual uniform Landau--Gonek estimate alone,
even added to those abstract hypotheses, is insufficient for the
Montgomery upper envelope in the abstract model class. This is
not an assertion about whether RH and ELI imply the result for
actual zeta. In the troublesome range x=exp(t), t far larger
than log T, the Landau--Gonek error is much too large to control
coherent low-height zero blocks. No new Landau--Gonek estimate
for the actual zeta function is claimed.

## Li_117 -- continuous displacement and exact atomic rigidity

Let
    C(t)=2 sum_n [cos(lambda_n t)-cos(gamma_n t)].
Since each absolute difference is at most |t| |lambda_n-gamma_n|,
the series converges uniformly on compact sets to an even real
continuous function, with |C(t)|<=2 |t| sum |lambda_n-gamma_n|.
For the particular radii of Li_110, the same splitting argument
as in Li_116, now without a cutoff, improves the bound to
    |C(t)|<<sqrt(1+|t|) log(2+|t|).
Only polynomial growth is required in the general rigidity proof.

Let Xi_lambda(z)=prod_n(1+z^2/lambda_n^2) and
Xi_gamma(z)=prod_n(1+z^2/gamma_n^2).
Under RH the latter is a constant multiple of xi(1/2+z):
the paired Hadamard product converges, its only zeros are the
actual symmetric pairs, and the possible exponential linear
factor is removed by evenness of xi about 1/2. The standard
order-one completed-zeta facts are those used in Li_24/Li_79.
Neither product has zeros in Re z>0.
Their logarithmic derivative difference satisfies exactly
    Xi_lambda'(z)/Xi_lambda(z)-Xi_gamma'(z)/Xi_gamma(z)
                         = integral_0^infty exp(-zt) C(t) dt.
Indeed the Laplace transform of 2 cos(bt) is 2z/(z^2+b^2).
The bound |t| sum displacements justifies absolute Fubini for
the paired differences on each closed right half-plane
Re z>=sigma>0. This derivation has no growing zero-cutoff
interchange.

Put
    G(s)=1/s+1/(s-1)-(log pi)/2+digamma(s/2)/2.
Suppose the model completion F_lambda(s)=Xi_lambda(s-1/2)
has, on Re s>1, an actual identity
    F_lambda'(s)/F_lambda(s)=G(s)-sum_(n>=2)b(n)n^(-s),
where the complex coefficients b(n) give an absolutely
convergent Dirichlet series on that half-plane.
Do not assume b(n)=Lambda(n). The true zeta identity is
the same expression with Lambda(n). Subtract them, set
s=1/2+z, and use the exact Laplace difference above to get
    integral_0^infty e^(-zt) C(t) dt
             = sum_(n>=2)(Lambda(n)-b(n))/sqrt(n) exp(-z log n),
for Re z>1/2.
Fix sigma>1/2. The two sides on z=sigma+i u are Fourier
transforms of finite complex measures: the weighted density
e^(-sigma t) C(t) dt, and the weighted atomic measure with
atoms at log n and masses (Lambda(n)-b(n))n^(-1/2-sigma).
Finiteness follows from the polynomial C bound and absolute
Dirichlet-series convergence. Fourier uniqueness of finite
measures proves equality. Since one is absolutely continuous
and the other purely atomic, both are zero. Thus b(n)=Lambda(n)
for all n>=2, and C=0 by continuity and evenness.
The logarithmic derivatives then coincide on Re z>0, so
the entire completions differ by a nonzero constant by
analytic uniqueness. Their zero multisets coincide.

This is a genuine rigidity theorem for summably perturbed
spectra, not the tautology that identical Euler products
determine identical functions. The new coefficients are
allowed to be arbitrary; their equality with Lambda follows.
The fixed common correction G and the exact Dirichlet-series
hypothesis are essential. None of the preceding approximate
Landau estimates implies this exact hypothesis.

## Li_118 -- distributional drift and monotonicity rigidity

For a sequence b of the reference or perturbed type put
    Z_b(t)=-2 Re sum_n exp(i b_n t)/(1/2+i b_n),
with the L2_loc meaning in Li_105/Li_113.
The difference
    U(t)=Z_lambda(t)-Z_gamma(t)
is a continuous function, represented by the locally uniformly
convergent paired-difference series. In fact for each compact
t-range the mean value theorem in b bounds its terms by
C(1+|t|)|lambda_n-gamma_n|, since the denominators are bounded
away from zero. The same argument for the differentiated
difference, or distributional differentiation followed by the
continuous C series, gives the exact C1 identity
    (D+1/2) U(t)=-C(t).
To see it without differentiating two conditionally convergent
series separately, use finite common-label partial sums:
(D+1/2) of their paired difference is the corresponding
finite negative cosine difference. Both sides converge
locally uniformly; pass to the integral first-order identity.
The exact solution is
    U(t)=exp(-t/2) U(0)
                - integral_0^t exp(-(t-u)/2) C(u) du.

For t>0 the actual explicit formula under RH is, a.e.,
    E_gamma_actual(t)=exp(-t/2)[psi(exp t)-exp t]
                       = Z_gamma(t)+exp(-t/2) a(t),
    a(t)=-log(2 pi)-(1/2) log(1-exp(-2t)).
This is Li_91/Li_105, with the standard half-weight convention
at jumps. Define the right-continuous model reconstruction
    psi_lambda(x)=psi(x)+sqrt(x) U(log x), x>1.
It agrees a.e. with the candidate spectral reconstruction
using the SAME actual archimedean terms; this definition
chooses the original right-continuous convention at jumps.
Differentiation of its smooth difference from psi proves
the local measure identity on (1,infinity):
    d psi_lambda(x)=sum_(n>=2) Lambda(n) delta_n(dx)
                        - C(log x) x^(-1/2) dx.
Every actual prime-power jump is preserved exactly.
The extra term is a continuous drift, not an altered atomic
prime coefficient. Equivalently, on the log line the signed
Fourier transform of the paired zero displacement is C(t),
and the genuine zero-sum distribution on t>0 is
    sum_(rho) exp(i Im(rho)t)
       =exp(t/2)-exp(-t/2)/(exp(2t)-1)
                    -sum_(n>=2) Lambda(n)/sqrt(n) delta_(log n).
The latter follows by applying D+1/2 to the explicit formula;
the derivative of a(t) is -1/(exp(2t)-1). Use distributions
locally, not a global absolute integral of its two exponentially
growing arithmetic pieces.

Suppose psi_lambda is nondecreasing on (1,infinity).
A nondecreasing locally bounded function has a nonnegative
distributional derivative. On intervals avoiding prime powers
the identity above forces C(log x)<=0 by continuity.
These intervals are dense, so C(t)<=0 for every t>0.
Evenness extends the inequality to all real t.

Let b0>0 be a common positive lower bound of both spectra.
Choose a real even nonnegative Schwartz probability kernel K0
whose Fourier transform is supported in (-b0,b0) and with
K0 positive a.e. and bounded below on [-1,1].
For example normalize the squared inverse transform of a
nonzero even nonnegative smooth bump supported sufficiently
near zero. Its inverse transform is entire and nonzero at zero;
its zeros on the real axis are isolated. Narrowing the bump
ensures positivity on [-1,1]. Fourier support of its square
is contained in the doubled bump interval.
For every real A, absolutely convergent paired-difference
integration gives
    integral_R K0(t-A) C(t) dt=0.
Indeed the bound |t| sum displacements is integrable against
the translated Schwartz kernel, and the Fourier transform
vanishes at each positive or negative spectral ordinate.
This holds for all A, not only A=0.

Because C<=0 on the whole line and K0 positive a.e.,
the identity implies C=0. By Li_117 the zero spectra are
identical. This establishes rigidity under monotonicity,
without assuming any Dirichlet-series identity for the
candidate. In particular every nontrivial perturbation
has C(t0)>0 at some t0>0, away from log prime powers
by continuity, and its reconstructed psi_lambda strictly
decreases on a nonempty interval there. The nontrivial
Li_110 reference perturbations necessarily have this defect.
They are not alternative nonnegative prime counting functions.

## Li_119 -- quantitative near-monotonicity stability

Keep the same setting and the exact gap averaging identity.
Write C_+=max(C,0), C_-=max(-C,0). For real A,
    integral K0(t-A) C_+(t) dt
                       = integral K0(t-A) C_-(t) dt.
In particular the full local absolute integral of C is
controlled by a weighted average of only C_+:
    integral_A^(A+1) |C(t)|dt
         <= (2/c0) integral_R K0(t-A) C_+(t)dt,
where c0=inf_[0,1] K0>0. This follows by bounding the
left side by c0^(-1) times the full K0-weighted absolute
integral, then using the gap identity.
The quantity integral_A^(A+1) C_+ is the normalized negative
continuous variation of the reconstructed Chebyshev function:
by Li_118 it equals the integral of x^(-1/2) times the
negative continuous part of d psi_lambda on [exp A,exp(A+1)].

For example, if
    sup_(A>=0) integral_A^(A+1) C_+(t)dt <= epsilon,
then the same bound holds on all real unit intervals with
a factor at most 2 by evenness. Summing the Schwartz kernel
suprema over integer-translated unit intervals shows
    sup_A integral_A^(A+1)|C(t)|dt <= C_K epsilon.
The constants depend only on the chosen common spectral-gap
kernel. The exact solution for U then gives
    |U(t)|<= exp(-t/2)|U(0)|+C_K' epsilon, t>=0,
by partitioning the integration into unit intervals backwards
from t and summing a convergent geometric progression.
Thus uniformly small normalized negative variation implies
uniformly small normalized spectral discrepancy at large t.

More importantly let L(t)=(1+log log(e^e+t))^2, t>=0.
It is asymptotic to (log log t)^2 as t->infinity.
Assume only the following moving condition:
    integral_Y^(Y+1) C_+(t) dt=o(L(Y)), Y->infinity.
The definition quantifies over all large real Y; no
subsequence or density statement is substituted.
To pass to the weighted integral in the displayed bound,
split the line into |t-A|<=A/2 and its complement for A large.
On the first region the unit-interval hypothesis is uniformly
o(L(A)), since all basepoints are comparable to A, and the
sum of Schwartz kernel suprema over unit intervals is
bounded uniformly in A. On the complement the polynomial
growth |C(t)|<=C(1+|t|) and rapid kernel decay give o(1):
use a decay power greater than 4 and integrate in t-A.
Thus integral_A^(A+1)|C(t)|dt=o(L(A)).
Apply the solution formula in Li_118, splitting at t/2.
The early portion is exponentially small by polynomial
growth, and the later portion is o(L(t)) by the unit-interval
bound and the convergent geometric sum. Consequently
    Z_lambda(t)-Z_gamma(t)=o((log log t)^2).
The same difference holds between the two normalized
right-continuous Chebyshev reconstructions, because their
archimedean terms agree.

This proves stability of both normalized limsup and liminf
under the stated quantitative near-monotonicity condition.
It is not a deduction of the condition from RH or ELI.
It would allow transport of the sharp extrema from a suitable
comparison spectrum to actual zeta, provided BOTH the sharp
comparison result and the negative-variation estimate were
actually supplied.

## Li_120 -- opposite phase models and quantitative arithmetic frontier

The existence proof of Li_110/Li_111 applies with any prescribed
sign sequence, with the same density and separation estimates.
Choose two realizations lambda^+ and lambda^- based on the
same actual reference under RH, same block endpoints H_j
and t_j=H_j^4, but align the newly assigned sine phases
toward -1 for lambda^+ and +1 for lambda^- at every j.
Both satisfy the strong ELI condition, preserved fixed-order
microscopic correlations, correct independent-phase limiting
tail, critical-line positive completion and the transported
Landau--Gonek bound of Li_116. They are distinct from the
reference. Their finite smoothed errors satisfy
    Z_(H_j)^+(t_j)-Z_(H_j)^-(t_j)
                    =(1/pi+o(1))(log H_j)^2,
by the same weighted-mass computation in Li_113.
Their continuous displacement from the actual reference is
defined by the common-label comparison of Li_118.

At least one of these two models fails the quantitative
near-monotonicity condition of Li_119. Otherwise the difference
of their actual model spectral errors would be o(L(t)) at
positive large t. Convolving with the positive bandlimited
kernel at scale H_j would then give o(L(t_j)) at t_j,
contradicting the displayed asymptotic because
L(t_j) is of order (log log H_j)^2. The convolution implication
uses the uniform local L2 bound of Li_113 on the far tails
and the uniform o-bound on |t-t_j|<=1. Alternatively the
paired-difference solution gives polynomial growth, which
is more than sufficient with the Schwartz kernel and
t_j=H_j^4. The finite smoothed errors are exactly those
convolutions as established in Li_113.
This contradiction does not need to assume actual Montgomery.
It shows that preserving the classical approximate
prime--zero arithmetic estimate does not even force the
additional near-monotonicity estimate sufficient for stability.

The new comparison route has two explicit requirements:
    KINGS_MONTGOMERY_SHARP_COMPARISON_SPECTRUM:
        construct a summably close reference comparison with
        the correct normalized signed extrema by an independent
        valid argument;
    KINGS_MONTGOMERY_QUANTITATIVE_ARITHMETIC_MONOTONICITY:
        for THAT comparison, its normalized negative variation
        integral_Y^(Y+1) C_+(t)dt=o((log log Y)^2).
Under actual RH and these two inputs, Li_119 would transfer
the exact Montgomery extrema. Neither new provider is established.
This is a stability route, not a claim that producing a useful
comparison is easier than the genuine arithmetic cancellation
of Li_97/Li_103/Li_106. Those prior providers and the lower-extremum
route remain registered and open.

The established result of this batch is the exact rigidity
and stability of arithmetic comparison, and the stronger
limitation of the classical approximate prime--zero law.
In particular actual monotonicity rules out the artificial
countermodels; it does not alone give the desired sharp upper
bound for genuine zeta. No conjecture closure, new zero-free
region or literature priority is asserted.

KINGS_MONTGOMERY_ARITHMETIC_RIGIDITY_ESTABLISHED_B_TIER is the
scope-limited construction signal, not actual Montgomery proof
or native certification. No numerical realization was sampled,
no Lean source or compilation, compiler assignment, local
kernel audit, request submission, polling, final certification,
database admission or theorem-binary publication.
