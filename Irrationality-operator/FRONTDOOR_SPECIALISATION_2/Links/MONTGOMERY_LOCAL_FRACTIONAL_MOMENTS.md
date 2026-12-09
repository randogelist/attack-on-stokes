# KINGS_MONTGOMERY_LOCAL_FRACTIONAL_MOMENTS

Branch: main. B-Tier analytical continuation; no native verification.
Mathematical donor: 23037ace331f00e35e37ddfa69f584214f666964
(MONTGOMERY_LOCAL_FOURTH_MOMENT.md, Li_100--Li_104).
Publication base: 23037ace331f00e35e37ddfa69f584214f666964.
Workflow observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no provider pin adoption, compiler assignment or execution.
Scope: Li_105--Li_109, additive to Links; the ordinary-zeta Montgomery
target, earlier Master, URH, Royal Court and frozen goal are unchanged.

## Scope

Retain the selected exact extremal law for the true right-continuous
Chebyshev function, E(t)=exp(-t/2)[psi(exp t)-exp t],
with normalization (log log t)^2 and constants +/-1/(2 pi).
The spectral conclusions here explicitly assume RH. The upper-envelope
providers and the lower-extremum provider are still open. None of the
new bounds claims to prove RH or ELI, and no new zero-free region is
asserted.

Use the actual von Mangoldt explicit formula, Riemann--von Mangoldt
counting with multiplicities, and the local frequency grouping of
Li_80, Li_91 and Li_100. For the literature context see Lamzouri,
An effective Linear Independence conjecture for the zeros of the
Riemann zeta function and applications, arXiv:2311.04860,
https://arxiv.org/abs/2311.04860 (conditional lower extrema);
Ng, Prime Number Error Terms, arXiv:2505.11295,
https://arxiv.org/html/2505.11295v1 (Introduction, quantitative
distributional issue and Section 8, open upper bound).
For the classical short-interval moment range see de la Breteche
and Fiorilli, On a conjecture of Montgomery and Soundararajan,
Conjecture 1.1, https://arxiv.org/abs/2009.05760.
The proofs below use elementary reproduction and local mean-square
arguments. No literature priority claim.

## Li_105 -- exactly bandlimited positive smoothing and terminal receiver

The symmetric true zero sum, under RH,
    Z(t)=-sum_rho exp(i gamma t)/rho, rho=1/2+i gamma,
is well defined in L2 on every compact real time interval.
Indeed the sums of absolute reciprocal coefficients in unit
ordinate bins are O(log(2+|j|)/(1+|j|)). A smooth compactly
supported majorant of any translated unit interval produces
a Fourier kernel bounded by C(1+|gamma-gamma'|)^(-2).
Group ordinates into unit intervals. The resulting row sums
are uniformly bounded, and the coefficient masses are square
summable. Thus the finite symmetric sums are L2 Cauchy
on each translated unit interval, with uniform tail bound
    integral_A^(A+1)|sum_(|gamma|>T) exp(i gamma t)/rho|^2 dt
                  << log^2(2T)/T, T>=2.
This tail estimate denotes the L2 limit and is uniform in
every real translate A. No separation or simplicity of zeros
is required. The actual explicit formula identifies the
limit almost everywhere for t>=1:
    E(t)=Z(t)+e^(-t/2)a(t),
    a(t)=-log(2 pi)-(1/2)log(1-e^(-2t)).
At jumps the half-weight convention can change E at a
countable set; this does not change any local integral.

Choose a fixed even nonnegative smooth bump b with support
[-1/2,1/2], positive in the interior, and decreasing on the
positive half-axis. Normalize the squared modulus of its
inverse Fourier transform to obtain an even nonnegative
Schwartz function K with integral one. Use Fourier transform
Khat(xi)=integral K(u)e^(-i xi u)du. Its transform is the
normalized autocorrelation of b, so 0<=Khat<=1, its support
is [-1,1], it is positive for |xi|<1, and Khat(0)=1.
It is even and smooth, and 1-Khat(v)=O(v^2) for |v|<=1.
It can also be taken decreasing for v>=0: by layer cake,
the convolution of even decreasing nonnegative functions
is even decreasing (first check overlaps of centered intervals).
This last choice is useful in the diagnostic below.

Extend E by zero on t<1, and define the new normalized smoothing
    S^b_h(t)=integral_R K(u) E(t+u/h)du, h>=2.
This is a companion to, not a replacement of, the center-
normalized compact prime smoothing S_h in Li_89. Its integral
exists under RH by the standard E(t)=O((1+t)^2) bound on t>=1.
The bandlimited spectral version is exactly finite:
    Z_h(t)=-sum_(|gamma|<=h) Khat(gamma/h) exp(i gamma t)/rho.
Convolution of Z with h K(h.) is Z_h. To justify this,
first convolve the finite symmetric sums and pass to the
limit using the uniform local L2 tail and the summable Schwartz
majorant on translated unit intervals. After convolution the
frequency sum is finite. On t>=3 one has
    S^b_h(t)=Z_h(t)+O_N(e^(-t/4)+h^(-N)t^(-N))
for each fixed N, with uniform constants. Indeed E-Z
is the decaying explicit-formula remainder on y>=1,
and is -Z on y<1, with uniformly bounded local L2 norm.
Split convolution at y=t/2. For y>=t/2 the remainder is
O(e^(-t/4)); for y<t/2 sum the unit-interval bounds times
the Schwartz bound for hK(h(t-y)), taking sufficiently many
decay powers. This gives the stated error. No convolution
of a noncompact kernel with exponentially growing unnormalized
psi is used.

For local upper control set X large, Y=log X, H=log Y,
I_X=[Y-2,Y+2], J_X=[Y-1,Y+1]. Take h_j=2^j H and stop
at the first h_J>=sqrt(X) Y^2, so h_J<2sqrt(X)Y^2.
The extra polynomial factor in Y relative to Li_100 is
needed for the noncompact positive smoothing tail.
Put R=Y^2, r=R/h_J<=X^(-1/2).
For t in [Y,Y+log 2], average the exact one-sided
monotonicity inequalities of Li_82 over |u|<=R at
t+r+u/h_J (forward) and t-r+u/h_J (backward).
The shifts have magnitude <=2r and the proper sign.
The normalized multiplicative loss is O(r |E(t)|),
and the prime main-term comparison costs
O(e^(t/2)r)=O(1). Since E(t)=O(Y^2) and K is Schwartz,
the omitted kernel mass times E(t) and the tail integrals
of E are O(1); for the latter use
|E(t+v)|<=C(1+|t+v|)^2 on the whole line after extension.
Thus
    S^b_(h_J)(t-r)-O(1)<=E(t)<=S^b_(h_J)(t+r)+O(1).
The shifted times belong to J_X for large X. This is
valid at the original right-continuous prime jumps.
Combining with the preceding smoothing remainder gives
the same receiver with Z_(h_J) in place of S^b_(h_J).

The low part satisfies
    sup_t |Z_H(t)|<=sum_(|gamma|<=H)1/|rho|
                 =(log H)^2/(2 pi)+O(log(2H)),
by the counting calculation Li_79 (replacing gamma by
|rho| has summable error). The exact telescoping identity
    Z_(h_J)=Z_H+sum_(j<J) D_(h_j), D_h=Z_(2h)-Z_h,
reduces the upper envelope to controlling the indicated
finite bandlimited differences.

## Li_106 -- local reproduction, fractional moments and truncated variance

The multiplier w(v)=Khat(v/2)-Khat(v) is supported on [-2,2]
and satisfies |w(v)|<<v^2 for |v|<=1. Thus D_h is finite,
with frequencies at most 2h, and the usual unit-bin bounds give
    sup_R |D_h|<<log(2h), sup_R |D'_h|<<h log(2h),
    integral_(I_X)|D_h|^2<<log^2(2h)/h.
For the first and last estimates the small-frequency masses
are O((1+|j|)log(2+|j|)/h^2); the remaining bins up to 2h
have masses O(log(2+|j|)/(1+|j|)). These bounds follow
from the actual zero counting, including multiplicities.
They hold uniformly in X,h>=2.

Choose a fixed Schwartz function R0 whose Fourier transform
is smooth, compactly supported, and equals 1 on [-2,2].
Set R_h(v)=h R0(hv). Then D_h=R_h*D_h exactly by the
finite frequency support. For t in J_X, split this
convolution at y in I_X. For the inner part Holder with
fixed 1<=p<infinity uses ||R_h||_(p')=O_p(h^(1/p)).
For the outer part |t-y|>=1, so rapid decay and the global
O(log h) supremum give a bound O_N(h^(-N)).
This proves the local reproduction inequality
    sup_(J_X)|D_h|
        <= C_p [h integral_(I_X)|D_h(t)|^p dt]^(1/p)
                +C_N h^(-N).
No derivative-persistence logarithm is lost. For fixed
p>2, eps>0 the OPEN provider
    integral_(I_X)|D_(h_j)(t)|^p dt
                    <= C/[h_j log^(p+eps)(2h_j)]
for all sufficiently large X and all j<J of Li_105
therefore implies
    sum_(j<J) sup_(J_X)|D_(h_j)|
          << (log H)^(-eps/p)+O(H^(-1))=o(1).
Use the integral test on log(2h_j)=log(2H)+j log 2.
The low coefficient mass and terminal receiver yield
    |E(t)|<= (log log t)^2/(2 pi)+O(log log t)
for all sufficiently large t, conditionally on RH and
this provider. This improves the logarithmic power in the
fourth-moment sufficient hypothesis from 6+eps in Li_101
to 4+eps for the new bandlimited differences, with any
fixed absolute moment p>2 also sufficient. It changes the
kernel and terminal cutoff, so it is not an unconditional
improvement of the actual fourth-moment estimate, nor an
assertion that either of the two prior moment providers
logically implies this new one.

A more targeted equivalent type of sufficient receiver
does not require a small FULL second moment. Fix eta>0 and
lambda_h=log^(-1-eta)(2h). In the inner convolution separate
the points where |D_h|<=lambda_h and its complement.
The former part is at most ||R0||_1 lambda_h. Cauchy--Schwarz
on the latter gives
    sup_(J_X)|D_h|
       <= C lambda_h
          +C [h integral_(I_X intersect {|D_h|>lambda_h})
                             |D_h|^2]^(1/2)
          +O_N(h^(-N)).
Thus a sufficient OPEN truncated variance provider is
    integral_(I_X intersect {|D_h|>lambda_h}) |D_h|^2
                         <= C h^(-1)lambda_h^2
uniformly on the same grid. The dyadic suprema then sum
to o(1). The p-moment provider above implies this one
for eta=eps/p, since on |D_h|>lambda_h,
|D_h|^2<=lambda_h^(2-p)|D_h|^p. In contrast, the full
second moment need not be unusually small. The entire
remaining burden is the variance contributed by relatively
large values. Neither truncated variance nor the p-moment
saving is proved here.

## Li_107 -- sharp local deterministic tail estimate under RH

The same local L2 tail bound of Li_105 proves an additional
actual theorem, independent of the new moment hypotheses.
There is an absolute C>0 such that, for all Y>=2 and V>=1,
    meas{t in [Y,Y+1]: |E(t)|>V}
                      <= C exp(-sqrt(2 pi V)).
For sufficiently large V choose H=exp(sqrt(2 pi V)-A)
with a large fixed A>0. The coefficient mass through H is
(log H)^2/(2 pi)+O(log H), so the constant A can be chosen
to give a bound at most V-c sqrt(V) for some c>0. Include
the bounded archimedean remainder, enlarging the lower
threshold on V if needed. If |E|>V, the true high-zero
tail must therefore exceed c' sqrt V in modulus.
Its squared integral over [Y,Y+1] is O(log^2 H/H), so
Chebyshev bounds the exceptional measure by O(1/H),
which is the claimed estimate. For bounded V increase C.
All constants are uniform in the translate; the argument
uses RH and the ordinary explicit formula, but no LI,
ELI, model distribution or short-interval prime-moment
conjecture. This is an upper tail bound with the exact
coefficient sqrt(2 pi) in its SINGLE exponential; it is
not the double-exponential tail of the random-phase model.

In particular for each eps>0, at threshold
    V=(1/(2 pi)+eps)(log log Y)^2
the measure on every unit interval [Y,Y+1] is
O_eps((log Y)^(-sqrt(1+2 pi eps))). The same statement with
the slowly varying log log t in place of log log Y follows
by using the smaller threshold at Y. This gives a local
density estimate, stronger than merely controlling a
single long time interval.

A further uniform moment consequence follows by layer cake:
for fixed p>=1, indeed with an absolute constant for all p>=1,
    integral_Y^(Y+1)|E(t)|^p dt
        <= C Gamma(2p+1)/(2 pi)^p.
Substitute u=sqrt(2 pi V) into
p integral_0^infinity V^(p-1) meas{|E|>V}dV.
Hence for every c<sqrt(2 pi),
    sup_(Y>=2) integral_Y^(Y+1) exp(c sqrt(|E(t)|))dt < infinity.
These bounds do not exclude an exceptional spike, even
one on every unit interval. In the actual arithmetic setting
the monotonicity persistence length of Li_82 can be as short
as a negative exponential in Y. Thus neither this exponential
integrability nor a limiting distribution proves the uniform
Montgomery upper constant. This is a quantitative distinction
also discussed at the level of distributional versus extremal
control by Ng, Prime Number Error Terms, Introduction and
Section 8. No best-known-priority claim is made for this bound.

## Li_108 -- compact Gevrey fractional-moment arithmetic transport

For a compact-window companion, choose any fixed a>1 and
use the compact Gevrey-a density in Li_56, obtained by
convolving uniform densities with lengths j^(-a)/zeta(a).
It is a symmetric probability measure about 1/2; translate
to center zero to obtain an even nonnegative smooth K_c
supported on [-1/2,1/2]. The derivative proof of Li_53/Li_56
gives ||K_c^(n)||_infinity<=C_a^(n+1)(n!)^a.
Keep the Li_89 CENTER-normalized compact smoothing S_h
with this new fixed kernel and B_h=S_(2h)-S_h; this is
distinct from the bandlimited normalized smoothing above.
The exact prime-window and continuous subtraction, and
the Li_100 terminal cutoff at sqrt X, apply unchanged.

Let L(z)=integral K_c(u)e^(zu)du. On z=rho/h with RH and
h>=2, the derivatives of K_c(u)e^(u/(2h)) satisfy the
same Gevrey bound uniformly in h. Integration by parts
and optimizing the derivative order give
    |L(rho/h)|<=C exp(-c(|gamma|/h)^(1/a)).
The same bound with altered constants holds at rho/(2h).
For the smoothed wavelet spectrum in Li_91, truncate at
    T_h=h (A log(2h))^a
where A is chosen large enough for a fixed required
power N. Dyadic counting of the discarded reciprocal
coefficients makes their total absolute mass O_N(h^(-N)).
The resulting finite polynomial has frequencies <=T_h
and global supremum O(log(2h)) as in Li_91. The exact
difference from B_h on I_X is O_N(h^(-N)+X^(-1/2)h^(-2)),
using the even-kernel archimedean remainder.
Apply the reproduction proof of Li_106, now at bandwidth
T_h, to this polynomial. For fixed p>=1, choosing the
truncation power sufficiently large, it yields
    sup_(J_X)|B_h|
      <= C (h log^a(2h) integral_(I_X)|B_h|^p)^(1/p)
          +O(h^(-2)+T_h^(1/p)X^(-1/2)h^(-2)).
The last errors sum to o(1) on the Li_100 grid
H=log log X<=h<sqrt X. Thus a compact OPEN provider is
    integral_(I_X)|B_h|^p <= C/[h log^(p+a+eps)(2h)],
for any fixed p>2, a>1, eps>0. It is sufficient for the
same sharp upper envelope under RH. For example p=3,
a=3/2 gives an absolute third moment with logarithmic
power 9/2+eps; a signed third moment is NOT sufficient.

The actual conventional arithmetic condition implying this
bound is, with A_p(X,ell)=(1/X)integral_X^(2X)
|psi(x+ell)-psi(x)-ell|^p dx,
    A_p(X,ell) <= C X^(p/2-1) ell/
                            log^(p+a+eps)(2X/ell).
Require it uniformly for large X and integer ell with
X^(1/10)<=ell<=C0 X/log log X, for each fixed sufficiently
large C0 (constants may depend on C0). This is the
same moving-length scope as Li_102 with a fractional
absolute moment. To prove transport, use its exact
finite Abel argument: for x=exp t in the local cell,
n=floor x, take D=ceil(32X/h)+2, L0=2D+1 comparable to X/h.
The compact profile w_x(d)=W(h log((n+d)/x)) has differences
bounded by C/L0 and zero endpoints. Integer-to-continuous
centering has error O(X^(-1/2)). Hence
    |B_h(t)|<=C X^(-1/2) L0^(-1)
         sum_(ell<=L0)|Delta_ell(n-D-1)|+O(X^(-1/2)).
Minkowski in Lp(I_X), conversion to the real x integral,
and finitely many comparable dyadic x-cells show that
all long prefixes have Lp norm
    << [X^(p/2-1)L0]^(1/p)
                        log^(-(p+a+eps)/p)(2h).
Short prefixes ell<O(X^(1/10)) have norm
O(X^(1/10)log X) by integer counting. After the outside
X^(-1/2) normalization this is negligible relative to
h^(-1/p) log^(-(p+a+eps)/p)(2h) throughout h<sqrt X,
since p>2. This proves the claimed compact transport.
The proposed moment size is weaker than the Gaussian
scale (ell log(2X/ell))^(p/2): their ratio (Gaussian
over the proposed upper bound) is
    (ell/X)^(p/2-1) log^(3p/2+a+eps)(2X/ell),
which tends uniformly to zero as X/ell->infinity.
The ordinary Montgomery--Soundararajan conjecture
specifies fixed positive-power separation from X and
does not give this moving transition uniformity. For
p=3 an available conjectural fourth absolute moment of
Gaussian size would also give its corresponding absolute
third upper bound by Holder in its stated range.
Do not infer a third absolute moment from a signed
third-moment asymptotic.

The compact moment provider may instead use the prime-only
P_h of Li_89. The two prime-power estimates of Li_90
apply to the new fixed compact kernel. On I_X,
    |P_h-B_h| << min(h^(-2)+exp(-c sqrt Y),
                      Y/h+Y log(2Y) exp(-Y/2)).
Split at h=Y^4. For h<=Y^4 the first bound, multiplied
by (h log^a h)^(1/p), has dyadic sum o(1);
for h>=Y^4 use the second, whose weighted sum is
O(Y^(1-4(1-1/p)) times log powers) plus an exponentially
small term through sqrt X, again o(1).
This proves transfer of the sufficient upper receiver
from the prime-only compact wavelet, without an
uncontrolled amplified prime-power error. King weights
also remain harmless by Li_94: O(X^(-3/2)) error has
negligible weighted sum on this grid.
No short-interval p-moment bound of the required size
is established by this transport.

## Li_109 -- diagnostic limit of zero counting and qualitative LI

There is a rigorous obstruction to proving the new local
moment saving from the zero-counting estimates and mere
qualitative linear independence alone. The following
is an ARTIFICIAL spectrum, not the zeros of an actual
L-function and not a counterexample to Montgomery.

Construct base positive frequencies lambda_n^0 from the
quantiles of the increasing Riemann--von Mangoldt main
term F(T)=T log(T/(2 pi))/(2 pi)-T/(2 pi) for large T.
Begin beyond a fixed T>2 pi and choose the quantile
normalization so the count is F(T)+O(1). Any perturbation
of every frequency by less than 1 preserves F(T)+O(log T)
and the O(log(2+T)) unit-interval count.

Choose small fixed alpha>0 and an increasing sequence
h_j tending to infinity so that the expanded intervals
[alpha h_j-1,2h_j+1] are pairwise disjoint; put t_j=exp(h_j).
For each base frequency inside one such interval choose
a perturbed lambda_n within distance less than 1 of
lambda_n^0 such that sin(t_j lambda_n)<-0.99.
This is possible on an open subinterval, since t_j is
arbitrarily large and the phase period is 2 pi/t_j.
Outside the expanded intervals use any small positive
perturbation interval. Enumerate the frequencies
and choose each outside the countable rational span
of those chosen previously. All open choices remain
possible, so the resulting spectrum is rationally
linearly independent and has the stated counting laws.
It is not claimed to satisfy any specified quantitative ELI.

Use the actual bandlimited K of Li_105, with even decreasing
Khat on [0,infinity), and define model wavelets
    D^model_h(t)=-2 Re sum_(lambda_n<=2h)
       [Khat(lambda_n/(2h))-Khat(lambda_n/h)]
                     exp(i lambda_n t)/(1/2+i lambda_n).
The multiplier is nonnegative, and on h<=lambda<=3h/2
it is bounded below by a positive constant (Khat
is positive on the compact interval [1/2,3/4]).
For h=h_j the count on that interval is >>h_j log h_j.
Every actual frequency in [alpha h_j,2h_j] belongs to
the assigned expanded base interval, so its contribution
at t_j has the same positive sign by the sine alignment
and the identity
    Re[exp(i lambda t)/(1/2+i lambda)]
       =[(1/2)cos(lambda t)+lambda sin(lambda t)]/
          (1/4+lambda^2).
For the large frequencies in question the cosine term
is harmless. The contribution from lambda<alpha h_j
has absolute bound O(alpha^2 log(2h_j)), using the
quadratic vanishing of the multiplier at zero and the
same local counting. Choose alpha small enough to
make this less than half the positive lower bound
from [h_j,3h_j/2]. It follows that
    D^model_(h_j)(t_j) >= c log h_j
for all sufficiently large j, with c>0 fixed.
The usual counting derivative bound is
O(h_j log(2h_j)). Hence the model remains at least
(c/2)log h_j over an interval of length c'/h_j.
On I_j=[t_j-2,t_j+2], for every fixed p>=1,
    integral_(I_j)|D^model_(h_j)(t)|^p dt
                        >>_p log^p(h_j)/h_j.
Take X_j=exp(t_j), so h_j=log log X_j is exactly
the initial frequency in the receiver of Li_105.
The claimed local logarithmic-saving provider would
fail for this spectrum, despite matching the
zero-density and unit-count laws and having qualitative LI.
The truncated-variance provider would also fail.
This only proves insufficiency of those abstract spectral
properties by themselves. It does NOT prove failure
of the providers for genuine zeta ordinates or settle
the role of stronger arithmetic constraints or ELI.

## Remaining frontier and completion signal

The new alternatives to Li_101 are
    KINGS_MONTGOMERY_LOCAL_FRACTIONAL_MOMENT
(the bandlimited p-moment or compact Gevrey p-moment
receiver in Li_106/Li_108, for some fixed p>2 and eps>0)
and the sufficient truncated-variance version of Li_106.
The low-amplitude constant, terminal smoothing comparison,
local reproduction, compact arithmetic transport and uniform
single-exponential local tail theorem are derived on paper.
The genuinely arithmetic local moment or truncated variance
saving remains OPEN. This batch reduces the needed moment
order and logarithmic loss; it does not supply the missing
cancellation. The diagnostic explains why adding qualitative
LI to counting estimates is not enough. Ordinary RH, the
uniform upper-envelope provider and lower-extremum
recurrence/ELI remain outstanding.

KINGS_MONTGOMERY_LOCAL_FRACTIONAL_RECEIVER_STRENGTHENED_B_TIER
is a scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native pass, final
certification, database admission or theorem-binary publication.

## Successor strong ELI obstruction

[Li_110–Li_115](MONTGOMERY_STRONG_ELI_OBSTRUCTION.md) strengthens Li_109 to a probabilistic existence construction satisfying even Lamzouri's stronger separation heuristic, preserving fixed-order reference spacing statistics and the correct limiting-distribution tail, with divergent normalized extrema. The model has a positive reflected entire completion but no actual zeta Euler-product identification. All original Montgomery providers remain open; no actual conjecture counterexample is asserted.
