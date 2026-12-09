# KINGS_MONTGOMERY_MAXIMAL_PNT

Branch: main. B-Tier analytical construction; the actual conjecture is OPEN.
Mathematical donor: 92b32dc7d06217e4b87e3752ff31a49236d8165d (Li_01--Li_78).
Publication base: 92b32dc7d06217e4b87e3752ff31a49236d8165d.
Workflow observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no pin adoption, compiler assignment or execution.
Scope: Li_79--Li_83, additive to Links. The user selected the ordinary
zeta-function Montgomery conjecture, not the broader automorphic
generalization. All previous targets and source-bound evidence remain
unchanged. No Change command or new frozen project goal is inferred.

## Exact target and literature

Write psi(x)=sum_(n<=x)Lambda(n), using the ordinary right-continuous
Chebyshev function, and ell3(x)=log log log x for large x. The target is

    limsup_(x->infinity) (psi(x)-x)/(sqrt(x) ell3(x)^2) = 1/(2 pi),
    liminf_(x->infinity) (psi(x)-x)/(sqrt(x) ell3(x)^2) = -1/(2 pi).

This is Montgomery's 1980 conjecture, not a result of the King theorem.
See Y. Lamzouri, An effective Linear Independence conjecture for the
zeros of the Riemann zeta function and applications, arXiv:2311.04860v2,
Theorem 1.2 and equation (5.1),
https://arxiv.org/html/2311.04860v2 .
Lamzouri proves the lower positive-extremum inequality and the
corresponding negative-extremum inequality conditional on ELI.
That theorem need not separately assume RH: if RH fails, stronger
power-sized oscillations already give those two inequalities.
ELI is not known, and the matching upper inequalities are open.
N. Ng, Prime Number Error Terms, arXiv:2505.11295, Conjecture 1.1
and Section 8, https://arxiv.org/html/2505.11295v1 , explicitly
raises the question whether the upper inequalities follow from ELI.
The broader automorphic Conjecture 3.2 is not substituted for
the selected ordinary-zeta target. No literature priority claim.

The analytical scope below is the actual zeta function, with its usual
Euler product, analytic continuation, functional equation and genuine
zero measure. All zero ordinates are counted with multiplicity.
Use RH as an explicit hypothesis for the real phase-sum formulas,
not as an already established result of Li_22--Li_78.

## Li_79 -- exact coefficient mass and RH-strength necessity

Let t=log x, E(t)=exp(-t/2)(psi(exp(t))-exp(t)), and extend E(t)=0
for t<1 when a whole-real-line smoothing is used.
The Riemann--von Mangoldt formula is unconditional:
    N(H)=H/(2 pi) log(H/(2 pi))-H/(2 pi)+O(log(2H)),
where N counts positive nontrivial zero ordinates with multiplicities.
In particular N(j+1)-N(j)=O(log(2+j)). Partial summation gives
    A(H)=2 sum_(0<gamma<=H) 1/gamma
        =(log H)^2/(2 pi)+O(log(2H)).
Thus the candidate low-height cutoff H=log t has precisely the
desired leading constant at scale (log log t)^2. This calculation
does not establish that the phases align or that high zeros cancel.

Under RH, the uniform truncated explicit formula recorded in
Lamzouri, equation (5.1), gives, for 1<=t<=X and T=exp(2X),
    E(t)=-2 sum_(0<gamma<=T) sin(gamma t)/gamma+O(1).
Replacing the exact reciprocal rho coefficients by the sine form
has absolutely bounded error, because sum gamma^(-2)<infinity.
At prime powers the change from half-weight to right-continuous psi
is O(log x/sqrt x), harmless. All constants here are absolute.

The eventual two-sided upper envelope in Montgomery's conjecture
implies RH. Indeed for any such bound the function
    E_corr(s)=s integral_1^infinity [psi(x)-(x-1)] x^(-s-1) dx
is holomorphic on Re s>1/2 by absolute local domination.
On Re s>1 it equals -zeta'/zeta(s)-1/(s-1).
Meromorphic uniqueness excludes every genuine zero with Re rho>1/2,
whose logarithmic derivative pole is nonremovable. Reflection gives RH.
Thus the desired exact law cannot be proved merely by treating RH
as if it were already unconditional in the project.

## Li_80 -- spacing-free high-zero mean-square bound

Assume RH. Let Y>=10, H>=2, T>=H, and put
    S_H(t)=-2 sum_(0<gamma<=H) sin(gamma t)/gamma,
    R_(H,T)(t)=-2 sum_(H<gamma<=T) sin(gamma t)/gamma.
Then |S_H(t)|<=A(H) pointwise. Uniformly in T and Y,
    (1/Y) integral_Y^(2Y) |R_(H,T)(t)|^2 dt
                    << (log(2H))^2/H.

Proof: bound the real sine sum by twice the modulus of its
positive-frequency exponential sum. Choose a fixed nonnegative
smooth compactly supported weight W on the real line with W>=1
on [1,2]. Expanding the smoothed square with weight W(t/Y)
produces the kernel (1/Y) integral W(t/Y) exp(i( gamma-gamma')t)dt,
whose modulus is O((1+Y|gamma-gamma'|)^(-2)).
Group ordinates into unit intervals [j,j+1), retaining the
actual multiplicities and the restriction H<gamma<=T.
Their coefficient masses a_j=sum 1/gamma are O(log(2+j)/j)
for j>=floor(H)>=2 (with an absolute adjustment for a
partially intersected initial interval). For |j-k|>=2 the
distance of ordinates is at least |j-k|-1; for nearby
intervals use the trivial bounded kernel. Hence the square
is at most C sum_(j,k) a_j a_k/(1+|j-k|)^2.
The row sums of the last kernel are bounded; the inequality
2 a_j a_k<=a_j^2+a_k^2 gives O(sum a_j^2).
Finally sum_(j>=floor H) log^2(2+j)/j^2 << log^2(2H)/H.
No individual zero-spacing lower bound, simplicity assumption,
or random-phase hypothesis is used.

Set H=log Y and T=exp(4Y). The uniform explicit formula
from Li_79 yields E(t)=S_H(t)+R_(H,T)(t)+O(1)
throughout [Y,2Y]. Since log log t=log log Y+O(1/log Y)
on this interval, A(H)/(log log t)^2 tends uniformly to 1/(2 pi).
Chebyshev's inequality gives, for each fixed eps>0,
    (1/Y) meas{t in [Y,2Y]:
       |E(t)|>(1/(2 pi)+eps)(log log t)^2}
       <<_eps 1/[log Y (log log Y)^2].
This is a density-one upper envelope at the conjectured scale
conditional on RH, not a uniform-in-t upper envelope. The
exceptional set is not shown to be empty. This estimate uses
classical zero counting and a deterministic mean-square argument;
it is not claimed to be a new best known result in the literature.

## Li_81 -- weighted phase-recurrence lower receiver

Choose an even, nonnegative Schwartz kernel K with integral one,
0<=Khat<=1, and Khat supported in [-1,1]. Here the Fourier
convention is Khat(v)=integral K(u)exp(-i v u)du.
Such a kernel can be constructed by taking an even nonnegative
nonzero smooth bump h supported in [-1/2,1/2], and normalizing
the squared modulus of its inverse Fourier transform to have
integral one. The Fourier transform of K is the normalized
autocorrelation of h, so it has the claimed support and
positivity; smoothness and evenness give 1-Khat(v)=O(v^2)
on [-1,1].

Put K_H(u)=H K(Hu) and, under RH,
    E_H(t)=integral_R K_H(u) E(t+u)du.
Since RH gives E(v)=O((1+|v|)^2) after the extension for v<1,
this integral exists. Apply the finite explicit formula on
|u|<=t/2, t>=2, with T=exp(4t); for t+u in [t/2,3t/2]
the formula holds uniformly. The mass of the full sine
polynomial is O((log T)^2)=O(t^2). Schwartz decay bounds
both its integrated tail and the E tail outside |u|<=t/2
by O(1), in fact by a negative power of t for H>=2.
Extending the integral of the finite sine sum to all u
and using evenness of K therefore proves, for 2<=H<=T,
    E_H(t)=-2 sum_(0<gamma<=H)
           Khat(gamma/H) sin(gamma t)/gamma+O(1),
uniformly in this range. The O(1) bound includes the
uniform error of the original explicit formula.

Define
    w_H(gamma)=2 Khat(gamma/H)/gamma, gamma<=H,
    A_K(H)=sum w_H(gamma),
    D_H^+(t)=sum w_H(gamma)(1+sin(gamma t)),
    D_H^-(t)=sum w_H(gamma)(1-sin(gamma t)).
These are actual finite zero-coordinate tests, D_H^pm>=0.
The smooth amplitude mass satisfies
    A_K(H)=A(H)+O(log(2H)),
since the difference is bounded by
C H^(-2) sum_(gamma<=H) gamma << log(2H).
Thus
    E_H(t)=A_K(H)-D_H^+(t)+O(1),
   -E_H(t)=A_K(H)-D_H^-(t)+O(1).

Consider the following open weighted phase-recurrence provider:
for every eps>0 there exist arbitrarily large H and times
t^+,t^- satisfying
    H<=t^pm<=exp(H^(1+eps)),
    D_H^pm(t^pm)<=eps (log H)^2.
The two signs may also use separate sequences H tending to infinity.
This is a targeted sufficient hypothesis; no equivalence with ELI
or proof of it from King independence is asserted. For example,
it would suffice to align the relevant sine phases to o(1) from
the desired signs on subsets carrying all but o(log^2 H) of the
weighted coefficient mass within the stated time horizon.

The provider gives
    +/- E_H(t^pm)>=(1/(2 pi)-eps)(log H)^2-O(log(2H)).
The kernel is nonnegative, with integral one, and the part
outside |u|<=t^pm/2 contributes o(1) as H tends to infinity.
For small fixed eps the right side is positive, hence there
exists a nearby r^pm in [t^pm/2,3t^pm/2] with the corresponding
signed E at least this lower bound minus 1. This follows
by averaging even if E has jumps. We have r^pm->infinity and
    log log r^pm <= (1+eps) log H+o(1).
Consequently the limsup of the normalized positive error,
and the limsup of its negative, are each at least
(1/(2 pi)-eps)/(1+eps)^2. Letting eps decrease to zero gives
the two conjectured lower inequalities under RH plus the
weighted phase-recurrence provider.
Alternatively Lamzouri's ELI theorem supplies the same lower
inequalities. Neither that theorem nor this receiver supplies
the conjectured upper bound.

## Li_82 -- uniform high-zero upper frontier and persistence of spikes

One sufficient upper provider, under RH, is
    sup_(Y<=t<=2Y) |R_(log Y,exp(4Y))(t)|
                            =o((log log Y)^2).
It is stronger than the averaged result of Li_80, and is not
claimed necessary for Montgomery's upper envelope. The low
sum bound A(log Y) and explicit formula would then give
    limsup_(t->infinity) |E(t)|/(log log t)^2<=1/(2 pi).
Together with Li_81 or the conditional ELI lower theorem
this would prove both exact extrema. No estimate at this
uniform scale has been established here.

There is a separate sufficient upper route using exceptional-set
measure, provided it is strong enough for actual prime jumps.
Write c0=1/(2 pi), L=log log Y and fix eps>0.
Suppose for some t0 in [Y,2Y] the positive error exceeds
(c0+eps)L^2. Monotonicity of psi gives for h>=0,
    E(t0+h)>=e^(-h/2) E(t0)
                   -e^(t0/2)(e^(h/2)-e^(-h/2)).
Likewise a negative excursion satisfies
    E(t0-h)<=e^(h/2) E(t0)
                   +e^(t0/2)(e^(h/2)-e^(-h/2)).
For all sufficiently large Y, a violation of the upper
absolute-value threshold persists in the appropriate
one-sided direction above the smaller threshold
(c0+eps/2)L^2 for an interval of length
    c eps L^2 exp(-Y)
with some sufficiently small absolute c>0. To check this,
use e^(t0/2)<=exp(Y), and the elementary exponential
estimates for h up to that length. The lower threshold is
positive, and the multiplicative normalization loss on the
chosen threshold is negligible as Y tends to infinity.
The interval lies in [Y-1,2Y+1]. Thus an estimate
    meas{t in [Y-1,2Y+1]:
           |E(t)|>(c0+eps/2)L^2}=o(exp(-Y))
for every eps>0 would suffice to exclude all such spikes.
The result of Li_80 only supplies a relative-measure bound
at a logarithmic rate, which is much too large. A limiting
distribution, ordinary almost-everywhere bound, or an
average without quantitative excursion control cannot simply
be substituted for the all-cutoff statement. This argument
does not assert that the exponential measure estimate is
necessary; it provides an explicit way to quantify the gap.

## Li_83 -- King and AHVRPNT exact receiver; evidence and frontier

The original King log-derivative weights satisfy
0<=W_c(n)-1<=n^(-2). Consequently
    |psi_c(x)-psi(x)|<=sum_n Lambda(n)n^(-2)<infinity,
uniformly in c and x, where psi_c inserts W_c in the
Mangoldt sum and retains the original x main term.
Thus the selected extremal law is exactly independent
of the admissible King code. Changing the code cannot
create or remove the leading extremal excursions.
The original King Dirichlet values reconstruct the genuine
arithmetic coefficients by Li_22 and Li_27, but their
transcendence-degree conclusion concerns the deformed
values over a countable base field. It supplies no bound
on linear forms in the fixed zero ordinates. In fact all
of the countably many ordinates can already be included
in the base field. This explains the specific missing
inference; it is not a logical independence theorem
asserting that no future use of King could prove ELI.

For the ordinary zeta function the sharp AHVRPNT prime
response is recovered conditionally from RH itself,
with the standard completion identifications:
    xi(s)=s(s-1) pi^(-s/2) Gamma(s/2) zeta(s)/2,
    C(s)=1/s-(log pi)/2+digamma(s/2)/2,
    P_X(s)=sum_(n<=X) Lambda(n)n^(-s)-integral_1^X u^(-s)du,
    P(s)=-zeta'/zeta(s)-1/(s-1).
Use the literal moving abscissa b_X=(log X)^(-1/2),
s=1/2+b_X+it. By the classical RH PNT bound,
Delta(x)=psi(x)-(x-1)=O(sqrt(x)log^2(2x)).
Stieltjes partial summation gives
    P(s)-P_X(s)=s integral_X^infinity Delta(u)u^(-s-1)du
                       -Delta(X)X^(-s).
This identity holds initially on Re s>1 and then on
Re s>1/2 by the RH bound. Uniformly for |t|<=T0 fixed,
the tail is bounded by
    O_(T0)(X^(-b_X) (log^2 X + log^2 X/b_X
                                    + log X/b_X^2 + b_X^(-3)))
     =O_(T0)((log X)^(5/2) exp(-sqrt(log X))) -> 0.
The standard completion identity is C-P=xi'/xi.
The Li_24 real logarithmic derivative formula under RH
is exactly the positive Poisson sum
    Re xi'/xi(1/2+b+it)=sum_gamma b/[b^2+(t-gamma)^2]
with ordinates counted with multiplicity, both signs.
For a continuous compactly supported real test f, each
fixed nearby zero contributes f(gamma) in the limit
b->0 after integration divided by pi. This is the
ordinary approximate-identity property of the Poisson
kernel. The distant zero tail is O_f(b sum gamma^(-2))
and tends to zero, after taking the finite nearby set
large enough to contain the support. Hence
    (1/pi) integral f(t) Re(C-P_X)(1/2+b_X+it)dt
                       ->sum_gamma f(gamma).
This is the principal mathematical sharp reconstruction
receiver. The literal Lean completion and twistCoeff
identifications remain formalization tasks; no axiom
is promoted. The project's AHVRPNTSharpCutoffClosure.lean
records ahvrpntUnconditional as an admitted standing
axiom, not as a native-certified unconditional proof.

The weighted zero-phase tests in Li_81 are compactly
supported continuous zero-measure tests after cutting off
a neighborhood of ordinate 0 containing no zeta zero.
Thus the principal AHVRPNT limit recovers them for each
fixed H and t. Neither pointwise test-function convergence
nor the above tail estimate controls the actual phase
recurrence or uniform rare excursions. In particular
one must not interchange the AHVR cutoff limit with
growing H,t without a quantitative justification.

The actual proof frontier is:
    (A) ordinary RH, e.g. the principal Li_75 direct
        Mertens cofinal energy provider;
    (B) KINGS_MONTGOMERY_WEIGHTED_PHASE_RECURRENCE
        (or the classical ELI route to the lower inequalities);
    (C) KINGS_MONTGOMERY_UNIFORM_HIGH_ZERO_CANCELLATION
        (or a sufficiently strong uniform upper-excursion estimate).
These are OPEN. The analytical receiving implications in
Li_79--Li_83 do not prove any of these missing inputs.
No new numerical zero-free range, Lean source, compiler
assignment, request, polling, local Lean/Lake/kernel
audit, native pass, final certification, database admission
or theorem-binary publication. The additive scope-limited
construction signal is KINGS_MONTGOMERY_RECEIVER_PREPARED_B_TIER,
not proof closure.

## Successor multiscale upper-envelope receiver

[Li_84–Li_88](MONTGOMERY_MULTISCALE_MOMENTS.md) strengthens the density estimate under RH and gives a sufficient logarithmic-order block-moment criterion for the upper envelope. The signed near-resonance bound, RH and lower-extremum provider remain open. No Montgomery closure is claimed.
