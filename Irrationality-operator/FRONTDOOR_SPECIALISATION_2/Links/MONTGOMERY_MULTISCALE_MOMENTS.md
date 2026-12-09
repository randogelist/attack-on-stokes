# KINGS_MONTGOMERY_MULTISCALE_MOMENTS

Branch: main. B-Tier analytical continuation; no native verification.
Mathematical donor: ab6ac18bdce49109b2b2639fa199ccda2ca26a93,
MONTGOMERY_MAXIMAL_PNT.md (Li_79--Li_83).
Publication base: ab6ac18bdce49109b2b2639fa199ccda2ca26a93.
Workflow observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no provider pin adoption, compiler assignment or execution.
Scope: Li_84--Li_88, additive to Links; existing King, Master, Royal Court,
URH and frozen project-goal targets unchanged.

## Scope

Retain the selected ordinary-zeta Montgomery conjecture, with
E(t)=exp(-t/2)(psi(exp(t))-exp(t)) for t>=1 and E(t)=0 below 1.
The claimed exact extrema are +/-1/(2 pi) after division by
(log log t)^2. We explicitly assume RH for the analytical receivers
here; RH remains an open provider within the project.
The Riemann--von Mangoldt counting and local counting estimates
are unconditional. All positive ordinates are counted with
multiplicity unless explicitly grouped.

Use the actual uniform explicit formula
    E(t)=-2 sum_(0<gamma<=exp(2X)) sin(gamma t)/gamma+O(1),
    1<=t<=X, under RH.
Reference: Y. Lamzouri, An effective Linear Independence Conjecture
for the zeros of the Riemann zeta function and applications,
arXiv:2311.04860v2, equation (5.1) and Theorem 1.2,
https://arxiv.org/html/2311.04860v2 .
Lamzouri supplies the lower extremal inequalities under ELI.
N. Ng, Prime Number Error Terms, arXiv:2505.11295, Section 8,
https://arxiv.org/html/2505.11295v1 , identifies the matching upper
bound under ELI as an open question. The deterministic estimates
below are written out in full; no literature priority claim.

## Li_84 -- one-sided smooth receiver with shortened zero cutoff

Choose an even nonnegative smooth compactly supported function f
on [-1/2,1/2] with integral one, and put K=f*f.
Then K is even, nonnegative, smooth, supported on [-1,1],
has integral one, and its Fourier transform Khat is real with
0<=Khat<=1. Use Khat(v)=integral K(u)exp(-ivu)du.
For Y>=10 put
    r_Y=exp(-Y)Y^(-2), T_Y=exp(Y)Y^4,
    Etilde_Y(t)=integral K(u) E(t+r_Y u)du.

For h>=0 small, monotonicity of psi gives the two exact inequalities
    E(t+h)>=exp(-h/2) E(t)
                    -exp(t/2)(exp(h/2)-exp(-h/2)),
    E(t-h)<=exp(h/2) E(t)
                    +exp(t/2)(exp(h/2)-exp(-h/2)).
On [Y,2Y] the RH bound from the classical explicit formula gives
|E(t)|=O(Y^2). Integrating the first inequality over the forward
shifted kernel and the second over the backward shifted kernel
uses 0<=h<=2r_Y and exp(t/2)<=exp(Y). Thus uniformly on [Y,2Y],
    Etilde_Y(t-r_Y)-O(Y^(-2)) <= E(t)
                              <= Etilde_Y(t+r_Y)+O(Y^(-2)).
This comparison respects the right-continuous convention of psi,
including at prime powers; no continuity of E is assumed.

For t in [Y-2,2Y+2] apply the cited explicit formula with X large
enough to cover the smoothing support, integrate, and then let
X tend to infinity with Y fixed. The uniform O(1) bound remains
O(1) after integrating a probability kernel. Fourier decay makes
the resulting smoothed zero series absolutely convergent, so
    Etilde_Y(t)=-2 sum_(gamma>0) Khat(r_Y gamma) sin(gamma t)/gamma+O(1).
For any fixed N>=1, repeated integration by parts gives
|Khat(v)|<=C_N(1+|v|)^(-N). The zero counting estimate, summed
on dyadic height intervals, shows that the tail above T_Y is
    <<_N (r_Y T_Y)^(-N) log(2T_Y)
    <<_N Y^(1-2N).
Consequently the uniform O(1) formula may be truncated at T_Y.
This is substantially shorter than the exp(4Y) cutoff of Li_80,
although still exponentially large. It is an upper-envelope
receiver, not a proof of the required zero cancellation.

## Li_85 -- spacing-free higher moments and improved density bound

Put H=log Y and define dyadic blocks h=2^j H, j>=0, h<T_Y, with
the last block truncated at T_Y. Group repeated ordinates if
desired; equivalently count with multiplicity. For each block set
    Z_(Y,h)(t)=sum_(h<gamma<=min(2h,T_Y))
                       Khat(r_Y gamma) exp(i gamma t)/gamma.
Write R_Y(t)=-2 Im sum_h Z_(Y,h)(t).
The low zeros gamma<=H have total coefficient mass bounded by
    A(H)=2 sum_(gamma<=H) 1/gamma
        =(log H)^2/(2 pi)+O(log(2H)),
by Li_79. The same bound applies with the smoothing weight.
No zero spacing, simplicity or independence hypothesis is needed
for the following higher moment argument.

Choose a fixed nonnegative smooth W, compactly supported on
the real line, with W>=1 on [1/2,3]. For sufficiently large Y,
W(t/Y)>=1 throughout I_Y=[Y-2,2Y+2]. Let a_j be the sum of
the positive block coefficients in the unit ordinate interval
[j,j+1). Riemann--von Mangoldt counting gives
    ||a||_1 <= C log(2h),
    ||a||_2 <= C log(2h)/sqrt(h).
Expand Z^k, for any integer k>=1, as a finite exponential sum.
Let b_l denote the mass of its coefficients whose total frequency
is in [l,l+1). The integer part of a k-tuple sum differs from
the sum of the k integer parts by an integer between 0 and k-1.
Consequently b is bounded pointwise by the sum of k shifts of
a convolved with itself k times. Young's inequality yields
    ||b||_2 <= k ||a||_1^(k-1) ||a||_2.
Use the Fourier expansion of the smoothed square integral of Z^k.
The kernel \widehat W(Y(lambda'-lambda)) is bounded by
C(1+Y|lambda'-lambda|)^(-2), with absolute constants for fixed W.
After grouping the total frequencies in unit bins, its absolute
row sums are bounded independently of k,h,Y. As in Li_80,
    (1/Y) integral_(I_Y) |Z_(Y,h)(t)|^(2k)dt
      <= C ||b||_2^2
      <= C k^2 (C log(2h))^(2k)/h.
Absorb the k^2 factor by increasing the fixed constant in the
exponential base; k^(1/k) is uniformly bounded. This proves
    (1/Y) integral_(I_Y) |Z_(Y,h)(t)|^(2k)dt
          <= (C log(2h))^(2k)/h.
It applies equally to partial blocks.

By Minkowski, the normalized L^(2k) norm of R_Y on I_Y is at most
    C sum_(j>=0) log(2^(j+1)H) (2^j H)^(-1/(2k))
       <= C H^(-1/(2k)) k (log(2H)+k).
The last estimate follows from the sums of a geometric series
and its first moment; it is uniform in k and Y. Extending the
finite sum by positive terms is harmless.

Let L=log H. For any fixed eps>0 choose
k=floor(c min(eps,1) L), with c>0 sufficiently small absolute,
and take Y large enough that k>=1. Markov's inequality at
threshold eps L^2/2 gives relative measure at most
    H^(-1) [C k(log(2H)+k)/(eps L^2)]^(2k)
       <= H^(-1) 2^(-2k) <<_eps H^(-1-c_eps),
for some c_eps>0. The low zero bound has the required leading
constant 1/(2 pi). Also log log t=L+O(1/log Y) uniformly on
[Y-2,2Y+2]. By the one-sided receiver in Li_84, a positive or
negative violation of the final threshold for E implies the
corresponding violation for one shifted smoothed value, with
only an O(Y^(-2)) change. Translation preserves measure, and
the two exceptional sets are controlled by the preceding estimate
(after allowing half the eps budget for the O(log H) low-mass
remainder). Thus, under RH, for each fixed eps>0,
    (1/Y) meas{t in [Y,2Y]:
       |E(t)|>(1/(2 pi)+eps)(log log t)^2}
       <<_eps (log Y)^(-1-c_eps).
This is a power improvement in log Y over the Li_80 density
bound. It remains a density statement, not an all-time bound.

## Li_86 -- multiscale moment-to-supremum receiver

A sufficient new arithmetic hypothesis is the following uniform
block-moment estimate, for all sufficiently large Y and the
dyadic blocks above. Set
    k_h=ceil(4 log(2Yh)), V_h=(log(2h))^2/h.
Require a fixed C_* independent of h,Y such that
    (1/Y) integral_(I_Y) |Z_(Y,h)(t)|^(2 k_h) dt
                 <= [C_* (k_h V_h+Y^(-4))]^(k_h).
This is a sufficient provider, not an established moment bound.
The small additive allowance Y^(-4) in the squared scale
avoids requiring unrealistically tiny bounds in the very
highest blocks. The corresponding amplitude allowances Y^(-2)
are summable over O(Y) blocks. It also distinguishes this
condition from a claim of literal independent phases.

To verify the receiver, termwise differentiation and the
local zero counting bound give
    |Z'_(Y,h)(t)|<=C h log(2h).
Put B_h=D(sqrt(k_h V_h)+Y^(-2)), with D>=2 sqrt(C_*)
and D>=1 fixed. If a point in [Y-1,2Y+1] has |Z|>2B_h,
then by the derivative bound a neighboring interval contained
in I_Y of length at least
    ell_h=min(1,B_h/(C h log(2h)))
has |Z|>=B_h. Its contribution to the moment would be
    (ell_h/Y) B_h^(2k_h).
But the hypothesized moment upper bound divided by
B_h^(2k_h) is <=4^(-k_h). Since
    1/ell_h <= 1+C h^(3/2)/sqrt(k_h),
the quantity Y 4^(-k_h)/ell_h tends uniformly to zero as Y
increases. The supposed violation is impossible.
Consequently
    sup_(Y-1<=t<=2Y+1)|Z_(Y,h)(t)|
       <= 2D(sqrt(k_h)log(2h)/sqrt(h)+Y^(-2)).

Sum over h=2^j H. Since log(2h)=log(2H)+j log 2 and
k_h<=C(log(2YH)+j), the exponentially decreasing factor
2^(-j/2) gives
    sum_h sqrt(k_h) log(2h)/sqrt(h)
       << log(2H) sqrt(log(2YH))/sqrt H
       << log log Y.
There are O(Y) nonempty blocks, so sum_h Y^(-2)=O(Y^(-1)).
Hence sup |R_Y|=O(log log Y) on the same interval.
The low coefficient mass and Li_84 give the sharp uniform
upper envelope with remainder
    |E(t)| <= (log log t)^2/(2 pi)+O(log log t)
for all sufficiently large t, under RH and this new provider.
Together with the weighted recurrence of Li_81 (or the
classical ELI lower-extremum theorem), this would prove
the exact selected Montgomery conjecture.

This explains the improvement in the proof strategy:
instead of one enormous moment for the full high-frequency
sum, each dyadic block only needs moment order O(log(Yh)).
The open hypothesis is still genuinely difficult and has
not been proved from RH, ELI or the original King theorem.

## Li_87 -- exact signed tuple expansion and crowding obstruction

Use the fixed W from Li_85. For one block group equal ordinates,
and write a_gamma=m_gamma Khat(r_Y gamma)/gamma>=0.
For ordered k-tuples G=(gamma_1,...,gamma_k) define
    a_G=prod_i a_(gamma_i), Lambda_G=sum_i gamma_i.
Then the exact nonnegative moment is
    (1/Y) integral_R W(t/Y)|Z_(Y,h)(t)|^(2k) dt
       = sum_(G,H') a_G a_H' W_hat(Y(Lambda_H'-Lambda_G)).
The right side is real by conjugate symmetry, but its
individual Fourier terms need not be positive.
Its matching-multiset contribution is bounded by
    W_hat(0) k! (sum_gamma a_gamma^2)^k
       <= (C k V_h)^k.
Indeed every ordered tuple has at most k! permutations,
and the squared coefficients sum to (sum a_gamma^2)^k.
The local zero count bounds sum a_gamma^2<=C V_h even
with repeated ordinates. Other exact additive relations, if
present, belong to the remaining sum, not the matched part.

Thus a sufficient provider for Li_86 is an UPPER bound on
the real signed sum over pairs of distinct multisets by
    [C (k_h V_h+Y^(-4))]^(k_h)
with a fixed constant for all the designated blocks.
Combining with the matching part and absorbing constants
gives the hypothesized moment inequality. This provider
must exploit the signs and phases of the Fourier kernel.

A counting obstruction proves why taking absolute values
of that remaining sum is not enough. Consider any full
dyadic block with Y^2<=h<2Y^2 (take the nearest block in the
specified dyadic grid). For large Y this lies below T_Y;
r_Y h tends to zero, so Khat(r_Y gamma)>=1/2 throughout.
Riemann--von Mangoldt gives sum a_gamma >= c log h.
The tuple frequencies lie in an interval of length kh.
Partition that interval into at most C(1+k h Y) bins
of length c_W/Y, with c_W>0 so small that
|W_hat(u)|>=c'_W>0 for |u|<=c_W. This is possible since
W_hat(0)>0 and the Fourier transform is continuous.
Cauchy--Schwarz on the nonnegative tuple masses in these
bins gives
    sum_(|Lambda_G-Lambda_H'|<=c_W/Y) a_G a_H'
       >= (sum a_gamma)^(2k)/(C(1+k h Y))
       >= (c log h)^(2k)/(C(1+k h Y)).
All these pairs contribute at least c'_W times this mass
to the ABSOLUTE sum of Fourier terms. Subtracting the
matching-multiset bound leaves the same leading lower
bound whenever the latter bound is negligible.
For k=k_h=ceil(4 log(2Yh)) and h comparable to Y^2,
the ratio of this near-pair lower bound to any fixed
Gaussian-style upper target [C(k_h V_h+Y^(-4))]^(k_h)
tends to infinity: up to fixed exponential factors it
is at least (h/(C' k_h))^(k_h)/(1+k_h h Y).
The matched contribution is negligible by the preceding
diagonal bound. Therefore an estimate of the absolute
off-diagonal sum at the required scale is impossible.
This does NOT contradict the signed moment provider:
the Fourier terms outside the tiny-difference cluster
can cancel the large positive cluster contributions.

The ELI conjecture provides a lower bound of order
exp(-T^(1+eps)) for specified nontrivial integer combinations
of zeros of height <=T. Lamzouri's quantitative independence
argument for the lower extrema operates on much shorter
height ranges, e.g. T<=(log Y)^(1-eps). It does not give
the signed cancellation here at h comparable to Y^2 or
larger. The exact counting obstruction also explains why
merely postulating no exact additive relations does not
resolve the near-resonant sums. Neither the moment condition
nor its failure for actual zeta ordinates is claimed.

## Li_88 -- exact remaining Montgomery frontier

The original upper provider of Li_82 is retained. The new
multiscale receiver gives an alternative sufficient target:
    KINGS_MONTGOMERY_SIGNED_BLOCK_MOMENTS
for the signed, non-matching tuple contribution in Li_87
at order k_h. Under RH this target implies the uniform
upper envelope with O(log log t) remainder by Li_86.
The lower extremum remains a separate provider
(Li_81 or ELI), and ordinary RH remains open as well.

The fixed finite moment and block observables are determined
by the genuine zero counting measure; the AHVRPNT receiver
of Li_83 can recover fixed finite smoothed observables, with
continuous tests and cutoffs avoiding boundary atoms.
No uniform control with Y,h,k_h growing is supplied by
that weak convergence or by King's algebraic independence.
In particular, there is no justified exchange of those
growing parameters with the AHVR reconstruction limit.
The new proven gains within the explicit RH scope are
the shortened one-sided smoothing cutoff, higher-moment
density estimate, matched-multiset estimate, and
absolute near-resonance crowding obstruction. The
signed block moments remain an unproved sufficient hypothesis.

KINGS_MONTGOMERY_MULTISCALE_RECEIVER_STRENGTHENED_B_TIER is the
scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native pass, final
certification, database admission or binary publication.

## Successor local prime-wavelet receiver

[Li_89–Li_94](MONTGOMERY_LOCAL_PRIME_MOMENTS.md) translates the signed moment task to compact centered prime windows, removes prime powers, and reduces the moment orders in an alternative upper receiver. The near moments, far signed fourth moment, RH and lower-extremum obligations remain open. No Montgomery closure is claimed.
