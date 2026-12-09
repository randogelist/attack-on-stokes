# KINGS_MONTGOMERY_LOCAL_PRIME_MOMENTS

Branch: main. B-Tier analytical continuation; no native verification.
Mathematical donor: c6aae679a12c21fdbbb52119dc12921ba719650f,
MONTGOMERY_MULTISCALE_MOMENTS.md (Li_84--Li_88).
Publication base: c6aae679a12c21fdbbb52119dc12921ba719650f.
Workflow observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no provider pin adoption, compiler assignment or execution.
Scope: Li_89--Li_94, additive to Links; the selected ordinary-zeta Montgomery
target, earlier URH, AHVRPNT, King, Royal Court and frozen goal are unchanged.

## Scope and evidence

Retain the actual right-continuous Chebyshev functions
    psi(x)=sum_(n<=x)Lambda(n), theta(x)=sum_(p<=x)log p,
    E(t)=exp(-t/2)[psi(exp t)-exp t].
The exact selected Montgomery target is limsup and liminf of
E(t)/(log log t)^2 equal to +1/(2 pi) and -1/(2 pi), respectively.
The prime-window identities, elementary counting estimates and
prime-power removals below are unconditional; the zero-spectrum
estimates and the resulting upper receiver explicitly assume RH.
The two new moment bounds are OPEN sufficient hypotheses, not
consequences proved from RH, ELI, AHVRPNT or King's theorem.

Literature: the actual von Mangoldt explicit formula is described
at https://mathworld.wolfram.com/ExplicitFormula.html and its
half-weight convention is used below. The classical strong PNT
is recorded at https://mathworld.wolfram.com/MangoldtSummatoryFunction.html .
Goldston--Montgomery's pair-correlation/short-interval variance
equivalence concerns second moments; see Languasco, Perelli,
Zaccagnini, Explicit relations between pair correlation of zeros
and primes in short intervals, J. Math. Anal. Appl. 394 (2012)
761--771, https://doi.org/10.1016/j.jmaa.2012.04.058 .
It does not supply the higher signed prime moments used here.
Lamzouri, arXiv:2311.04860, supplies the lower extremal inequalities
under ELI; Ng, Prime Number Error Terms, arXiv:2505.11295,
Section 8, discusses the open upper bound. These references are
external context, not verification of the new receiving theorem.
No literature priority claim is made.

## Li_89 -- exact compact prime wavelets and dyadic telescoping

Fix an even nonnegative smooth function K supported in [-1,1]
with integral one, as in Li_84. Put F(v)=integral_(-infinity)^v K(u)du
and W(v)=F(v)-F(2v). Then W is smooth, compactly supported in
[-1,1], odd and has integral zero. Use the center-normalized
smoothing (distinct from the Li_84 convention):
    S_h(t)=exp(-t/2) integral K(u)
                     [psi(exp(t+u/h))-exp(t+u/h)]du, h>=2.
Write B_h(t)=S_(2h)(t)-S_h(t). The antiderivative of
2h K(2h v)-h K(hv) is -W(hv). Integration by parts against
the locally finite signed measure d[psi(exp(t+v))-exp(t+v)]
gives the exact identity
    B_h(t)=exp(-t/2) sum_n Lambda(n) W(h(log n-t))
        - exp(t/2)/h integral_(-1)^1 W(u) exp(u/h) du.
There is no boundary term because W vanishes at both
endpoints. The smoothing and the Stieltjes formula handle
prime jumps without changing the original right-continuous
definition. Only n in [exp(t-1/h),exp(t+1/h)] contribute.

Define P_h(t) by replacing the discrete Mangoldt sum above
by sum_p log(p) W(h(log p-t)), retaining the same continuous
subtraction. Equivalently P_h is the same smoothing difference
formed with theta instead of psi. The continuous main term
has magnitude O(exp(t/2)/h^2), since integral W=0, but it
CANNOT be discarded at polynomial h. These local wavelets
are real, not the complex sharp zero blocks Z of Li_85.

For arbitrary H>=2 and h_j=2^j H, the exact telescoping law is
    S_(h_J)(t)=S_H(t)+sum_(j=0)^(J-1) B_(h_j)(t).
For Y sufficiently large and H=(log Y)^(1+eta), eta>0 fixed,
choose the least J with h_J>=exp(Y). Thus exp(Y)<=h_J<2exp(Y)
and there are O(Y) dyadic blocks h_j<exp(Y). By monotonicity of
psi, for t in [Y,2Y] the forward shifted smoothing at
t+1/h_J is at least exp(-1/(2h_J)) E(t)
minus O(exp(t/2)/h_J); the backward shifted smoothing
at t-1/h_J is at most exp(1/(2h_J)) E(t)
plus O(exp(t/2)/h_J). This follows by comparing psi at
every point of the respective one-sided integration intervals
with its value at exp(t), and bounding exp(v)-1 for
|v|<=2/h_J. In particular
    E(t)<=exp(1/(2h_J)) S_(h_J)(t+1/h_J)+O(1),
    E(t)>=exp(-1/(2h_J)) S_(h_J)(t-1/h_J)-O(1).
Hence controlling the finite telescoping sum controls both
signs of the actual, unsmoothed prime error. No uniformity
in a limit of discontinuous Fourier sums is being assumed.

## Li_90 -- unconditional removal of all prime powers

The classical strong PNT for theta gives
    psi(x)-theta(x)=sqrt(x)
             +O(sqrt(x) exp(-c sqrt(log x))), x sufficiently large.
Indeed the squares contribute theta(sqrt x) and all higher
powers contribute O(x^(1/3) log(2x)) by Chebyshev's bound,
absorbed by the displayed error after decreasing c.
For t in I_Y=[Y-2,2Y+2] and h>=2, substitution in the
two smoothed quantities gives
    B_h(t)-P_h(t)
      =integral K(u)[exp(u/(4h))-exp(u/(2h))]du
                         +O(exp(-c' sqrt Y)).
The linear terms vanish by evenness of K, so the first
integral is O(h^(-2)). Thus for a fixed sufficiently large
constant C and c'>0,
    |B_h(t)-P_h(t)|<=e_h(Y),
    e_h(Y)=C[h^(-2)+exp(-c' sqrt Y)].
For the entire dyadic range of Li_89,
sum_j e_(h_j)(Y)=O(H^(-2)+Y exp(-c' sqrt Y))=o(1).
This removes the prime powers from the telescoping receiver
without any new RH input or lost continuous main term.

There is also a useful direct high-frequency bound.
The number of possible integer bases of kth powers in
[exp(t-1/h),exp(t+1/h)] is at most
C(exp(t/k)/(kh)+1). Their prime logarithms are at most
C t/k, and k<=C t for large t. Using
sum_(k>=2,k<=Ct) exp(t/k)/k << exp(t/2) and
sum_(2<=k<=Ct)1/k<<log(2t) gives
    |B_h(t)-P_h(t)|<<Y/h+Y log(2Y) exp(-Y/2),
uniformly on I_Y. One can use the minimum of these two
prime-power error bounds. The square-pair cancellation
and this direct bound are independent of any higher prime
correlation assumption.

## Li_91 -- exact wavelet spectrum and established mean-square bounds

Assume RH. Let L(z)=integral K(u)exp(zu)du be the entire
Laplace multiplier of the compact window. The actual
von Mangoldt explicit formula, with half weights at jumps,
has nontrivial-zero part -sum_rho exp(rho t)/rho and
archimedean part a(t)=-log(2 pi)-(1/2)log(1-exp(-2t)).
For t>1 its smoothed identity is
    S_h(t)=-sum_rho exp(i gamma t)L(rho/h)/rho
               +exp(-t/2) integral K(u)a(t+u/h)du,
rho=1/2+i gamma, with multiplicities.

For justification of this smoothing, the symmetric zero
sum for E converges in L2 on each fixed compact positive
time interval. Group the frequencies by unit intervals
and use the smooth-majorant Fourier row-sum argument
of Li_80: their absolute coefficient masses at ordinates
of size j are O(log(2+|j|)/(1+|j|)), with square-summable
tails. Thus the finite sums are L2 Cauchy. The classical
pointwise explicit formula away from prime powers
identifies the L2 limit almost everywhere. Testing
against the compact smooth kernel then gives the displayed
identity. Its smoothed series and its derivatives converge
absolutely by rapid Fourier decay, so it holds at all
positive t in the stated smoothing domain.

For h>=2 and Re rho=1/2, L is bounded by exp(1/(2h)) at
rho/h. Also |L(rho/h)|<<_N(1+|gamma|/h)^(-N) by integration
by parts; derivatives of K(u)exp(u/(2h)) have uniform
bounds. The low-amplitude identity Li_79 therefore gives
    |S_h(t)| <= (log h)^2/(2 pi)+O(log(2h))
uniformly for t>=2. The contribution gamma>h is O(log h)
by summing dyadic tails, and the factor exp(1/(2h))
does not affect the leading constant. In particular
    |S_H(t)|<=(1+eta)^2(log log Y)^2/(2 pi)
                                 +O_eta(log log Y).

Put w_h(rho)=L(rho/(2h))-L(rho/h). Evenness implies
w_h(rho)=O((|rho|/h)^2) for |gamma|<=h. For all larger
ordinates w_h=O_N((1+|gamma|/h)^(-N)).
Hence the B_h zero coefficients -w_h(rho)/rho, grouped by
unit ordinate bins of either sign and replaced by their
absolute masses a_l, satisfy
    sum_l a_l << log(2h),
    sum_l a_l^2 << log^2(2h)/h,
    sum_rho |gamma w_h(rho)/rho| << h log(2h).
For the squared-mass estimate, the low bins are bounded
by O((1+|l|) log(2+|l|)/h^2), whose squares sum to
O(log^2 h/h) through h. The higher bins have rapid
power decay and give the same order. The other two
estimates follow by the identical split with one power.
The archimedean smoothing difference and its derivative
are O(exp(-t/2)h^(-2)), using smoothness on t>=1 and
evenness of K.

Thus
    sup_(t in I_Y)|B'_h(t)| << h log(2h),
    (1/Y) integral_(I_Y)|B_h(t)|^2dt << log^2(2h)/h
                                                    +exp(-Y)h^(-4).
The second estimate is the Li_80 smooth-majorant
Fourier row-sum bound, now applied to the absolutely
convergent spectrum with both signs. The same grouped
convolution argument as Li_85 also gives, for integer k>=1,
    ||B_h||_(2k,normalized I_Y)
          <= C log(2h) h^(-1/(2k))+C exp(-Y/2)h^(-2).
Indeed the k-fold bin masses have l2 norm bounded by
k||a||_1^(k-1)||a||_2; the polynomial k factor is absorbed
in C after taking the 2kth root. Normalization uses 1/Y
in the integral. The constants are independent of h,Y,k.
This is an established RH-conditional bound, not a
Gaussian high-moment estimate.

For the far dyadic range h>=Y^10, Minkowski and the
second moment show
    ||sum_(h>=Y^10) B_h||_(2,normalized I_Y)
                           << log(2Y)/Y^5.
The direct prime-power bound in Li_90, summed over these
blocks, is O(Y^(-9)+Y^2 log(2Y) exp(-Y/2)).
Thus the same mean-square norm bound holds for their
prime-only sum. In particular its exceptional relative
measure at threshold one is O(log^2(2Y)/Y^10).
This controls typical far-band excursions, but not
their supremum. The pointwise upper bound is still open.

## Li_92 -- reduced moment orders and sharp upper receiver

For every fixed eta>0, take H=(log Y)^(1+eta), the grid
h=2^j H<exp(Y) from Li_89, and I_Y=[Y-2,2Y+2].
Write a_eta=min(eta/(1+eta),1/2)>0. Consider these two
OPEN moment estimates for the actual real prime wavelets:

(NEAR) For H<=h<Y^10, put
    k_h=ceil((16/a_eta) log(2Yh)/log h).
Require
    (1/Y) integral_(I_Y)|P_h(t)|^(2k_h)dt
                  <= [C_eta k_h log^2(2h)/h]^(k_h).

(FAR) For Y^10<=h<exp(Y), require
    (1/Y) integral_(I_Y)|P_h(t)|^4dt
                  <= C_eta log^4(2h)/h^(3/2).

The constants may depend on the fixed eta and kernel,
but not on Y or the block h. These are an alternative
receiver, not asserted to follow from Li_86, which used
different sharp frequency blocks and an additive floor.
The far bound is weaker in the power of h than the
Gaussian fourth-moment prediction with h^(-2).
The near order is at most O_eta(log Y/log log Y), and
is O_(eta,c)(1) when h>=Y^c for fixed c>0. Thus no
logarithmically growing moment order is needed above
polynomial height. Both estimates must actually be
proved, with the full stated uniformity.

Proof of the receiver: for a threshold b>0, suppose
|B_h(t0)|>2b+e_h(Y) at t0 in [Y-1,2Y+1]. The derivative
bound in Li_91 gives a neighboring interval inside I_Y,
of length at least ell=min(1,b/(C h log(2h))), on which
|B_h|>b+e_h(Y), and therefore |P_h|>b by Li_90.
The normalized 2kth prime moment is then at least
(ell/Y)b^(2k). This argument does not need a derivative
bound for P_h itself.

For the near band set b_h=log(2h)(H/h)^(1/4).
The ratio of the hypothetical moment upper bound to
b_h^(2k_h) is [C_eta k_h/sqrt(Hh)]^(k_h).
Since h<Y^10, k_h<=C'_eta log Y, and H=(log Y)^(1+eta),
    C_eta k_h/sqrt(Hh)
      <= C''_eta H^(-eta/(1+eta))(H/h)^(1/2)
      <= C''_eta h^(-a_eta).
For Y sufficiently large this is <=h^(-a_eta/2).
Thus the moment ratio is <=(2Yh)^(-8), by the specified
k_h. Meanwhile Y/ell<=C Y h^(5/4), which contradicts
the lower moment contribution of a violation.
It follows that sup |B_h|<=2b_h+e_h(Y) on the core
interval. Summing b_h over the geometric grid yields
O(log(2H)), by the factor 2^(-j/4).

For the far band take b_h=log(2h)h^(-1/40).
The ratio of the fourth moment upper bound to b_h^4 is
<=C_eta h^(-3/2+4/40). The persistence length has
1/ell<=C h^(1+1/40), so their product with Y is
<=C_eta Y h^(-3/8), tending uniformly to zero
for h>=Y^10. Again violations are impossible.
The sum of these b_h is O(log(2Y)Y^(-1/4))=o(1).
The total e_h(Y) is o(1) by Li_90.

Combine with the low-frequency estimate in Li_91,
the exact finite telescoping and one-sided comparison
of Li_89. For each fixed eta, RH and NEAR/FAR imply
    |E(t)| <= [(1+eta)^2/(2 pi)](log log t)^2
                                      +O_eta(log log t).
The terminal smoothing exponential factors change this
bound by o(1); its comparison cost is O(1).
If the two providers hold for every eta>0 (or a fixed
sequence decreasing to zero), take the limsup then
eta->0. This proves the sharp Montgomery upper envelope
    limsup_(t->infinity)|E(t)|/(log log t)^2 <= 1/(2 pi).
A single fixed positive eta gives only the inflated
constant, not the exact target. The lower extrema
remain a separate condition, as in Li_81 or ELI.

## Li_93 -- exact four-prime correlation and unconditional repeated terms

Define the signed locally finite prime measure
    dnu(u)=sum_p log(p) delta_p(du)-du, u>0.
Then
    P_h(t)=exp(-t/2) integral W(h(log u-t)) dnu(u).
All t in I_Y and h>=2 use only u in the compact
interval [exp(Y-3),exp(2Y+3)]. The fourth moment has the
exact finite-measure expansion
    (1/Y) integral_(I_Y) P_h(t)^4 dt
       =integral Q_(Y,h)(u_1,u_2,u_3,u_4)
                      dnu(u_1)dnu(u_2)dnu(u_3)dnu(u_4),
    Q_(Y,h)=(1/Y)integral_(I_Y) exp(-2t)
                         prod_(i=1)^4 W(h(log u_i-t))dt.
Fubini is ordinary finite Fubini, and all discrete
prime sums are finite. The signed kernel vanishes
unless max log u_i - min log u_i <=2/h. Thus the far
moment is a genuine local, centered four-point
arithmetic correlation. Continuous terms are included
with their exact signs. Replacing dnu by a positive
prime measure would change the target.

One class is already bounded unconditionally: the
purely atomic ordered quadruples involving at most
two distinct primes (including all multiplicity
patterns, not merely two matched pairs).
For fixed t, the number of eligible primes is at most
C(exp(t)/h+1) by counting integers, while each
normalized atomic weight exp(-t/2)log(p)W(...) has
modulus at most C Y exp(-t/2) on I_Y. There are at most
C(exp(t)/h+1)^2 such quadruples. Thus their total
absolute contribution at t is
    <<Y^4 exp(-2t)(exp(t)/h+1)^2
    <<Y^4/h^2
for h<exp(Y), since exp(t)/h>=exp(-2).
After integration with normalization 1/Y the same
bound holds. For h>=Y^10 this is at most
C Y^(-1) h^(-3/2), in particular smaller than the
required FAR upper scale.

Let C_(Y,h) be the remaining signed sum/integral:
all purely atomic terms with three or four distinct
primes, together with every term involving the
continuous subtraction. The preceding calculation
shows that an upper bound
    C_(Y,h)<=C_eta log^4(2h)/h^(3/2)
uniformly in the far range is sufficient for FAR,
and FAR conversely bounds this remainder up to the
negligible repeated-term error. There is no need to
bound its absolute summands. Such a bound is not
proved here. The kernel restricts prime differences
to size O(exp(2Y)/h), still a growing interval of
shifts; a fixed-pattern Hardy--Littlewood asymptotic
without quantitative uniformity over these shifts
cannot just be inserted. The ordinary pair correlation
variance theorem is a second-moment result, and
does not by itself prove this signed fourth moment.

## Li_94 -- exact arithmetic frontier and preserved King readout

For real |u|<=1 define centered signed short-interval
increments
    I_h(t,u)=exp(-t/2)[theta(exp(t+u/h))-theta(exp t)
                             -(exp(t+u/h)-exp t)].
The expression for P_h is exactly
    P_h(t)=integral K(u)[I_(2h)(t,u)-I_h(t,u)]du.
This follows directly from the two smoothing formulas
and uses the center normalization. Hence bounds on
the normalized L^(2k) norms of the conventional
centered short-interval increments at h and 2h,
uniform over |u|<=1 and with the required order k,
would imply the corresponding wavelet estimates by
Minkowski. This gives another sufficient arithmetic
input; no claim of an equivalent standard short-interval
conjecture or proof of its required uniformity is made.

King weighting changes each discrete normalized local
wavelet by at most
    C exp(-t/2) sum_(n<=exp(t+1/h), n>=exp(t-1/h))
                                 Lambda(n)n^(-2)
    << exp(-3t/2),
using Chebyshev and 0<=W_c(n)-1<=n^(-2). This estimate
is uniform in admissible King codes. For the near
range its effect is negligible on the proposed
moment scale; for the far range h<exp(Y) it is
exponentially smaller than log(2h)h^(-3/8).
The arithmetic criterion is therefore preserved by
King weights, with enlarged constants if necessary.
The coefficients are recoverable by Li_22 and Li_27.
Neither their recovery nor algebraic independence
is an estimate of the signed prime correlations.

Remaining alternative upper provider:
    KINGS_MONTGOMERY_LOCAL_PRIME_MOMENTS
consists of the NEAR and FAR estimates in Li_92,
for every fixed eta>0 (or a sequence eta->0).
The old upper provider Li_82 and signed-block
provider Li_88 remain intact. This is a reduced-order
prime-local route, not a claim that the old provider
logically implies this new one.
The actual arithmetic moments, ordinary RH, and
the weighted lower-extremum recurrence (or ELI)
remain open. The unconditional improvements are
the exact local arithmetic identity, complete
prime-power removal in the telescoping receiver,
and repeated-prime fourth-moment control; under RH
the low-amplitude, derivative and far-tail average
bounds are established. No sharp all-cutoff PNT
upper bound or conjecture closure has been obtained.

KINGS_MONTGOMERY_LOCAL_PRIME_RECEIVER_STRENGTHENED_B_TIER
is a scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native work pass,
final certification, database admission or theorem-binary publication.

## Successor centered Hardy–Littlewood aggregate

[Li_95–Li_99](MONTGOMERY_CENTERED_HL_AGGREGATE.md) controls every repeated centered index under RH and the weighted distinct singular-series model unconditionally. The exact signed aggregate error is equivalent to FAR under RH. The Master fixed-system limit does not give the requisite moving-system rate; all open providers remain explicit.
