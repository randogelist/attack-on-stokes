# KINGS_LINKS_URH_LOCAL_MOBIUS_GRAM

Branch: main. B-Tier analytical continuation; not native-verified.
Mathematical donor: 9c0f33b5f60d8ee18765f2c058c6be54903a05f5,
URH_MOBIUS_HARDY_GRAM.md, Li_63--Li_67.
Publication base: 9c0f33b5f60d8ee18765f2c058c6be54903a05f5.
Provider observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no pin adoption, compiler assignment or execution.
Scope: Li_68--Li_73, additive to Links; the previous finite Hardy Gram,
King, Master, Royal Court and frozen project-goal targets are unchanged.

## Scope and normalization

Fix one actual primitive Dirichlet character chi of conductor q>=1.
The q=1 case denotes the zeta function. Let r=1 for q=1 and zero otherwise.
Use its true Euler product, meromorphic continuation and reflected
nontrivial zero symmetry. Let beta=max(1/2,sup Re rho) and delta=beta-1/2,
with beta=1/2 for an empty zero set. Thus GRH_chi iff delta=0.
Use the classical fixed-character Mertens bounds recorded and proved
or sourced in Li_64 and Li_66:
    sum_(n<=Y) mu(n)chi(n)=O_(chi,eps)(Y^(beta+eps)),
    sum_(n<=Y) mu(n)chi(n)=O_chi(Y exp(-c_chi sqrt(log Y))).
The first is the actual zero-abscissa bound, not an unconditional
numerical improvement in beta. Constants in the second are for
fixed characters. The fixed-conductor form of the classical
strong Mertens theorem is also stated in the Mobius Siegel--Walfisz
section at https://kokunoyumeto.github.io/open-math-courses-public/courses/NT-DIRL/NT-DIRL-11.html .
No new zero-free region is claimed.

This extension shortens the finite divisor receiver, sharpens its
zero lower bounds, and isolates the off-diagonal cancellation.
It does not prove that the off-diagonal terms cancel. Exact analytic
coverage of every object in the original UniversalCompletedLFamily U,
including non-Dirichlet objects, remains open. All arithmetic
coefficients can be reconstructed from the actual King primitive
character coordinates as in Li_22 and Li_63; no inequality is inferred
from the King transcendence-degree theorem alone.

## Li_68 -- distributed principal normalization and bounded coefficients

Use integer U>=2. For q>1 choose the unadjusted Mobius truncation
a_U(d)=mu(d) for d<=U, zero otherwise, as in Li_64.
For q=1 replace the two isolated correction coefficients of Li_48
by a new companion supported on two disjoint blocks:
    I_1={U+1,...,2U}, I_2={3U+1,...,4U}.
Let a_U(d)=mu(d) for d<=U, a_U(d)=c_i(U) on I_i, zero otherwise.
Write
    A0=sum_(d<=U)mu(d)/d,
    B0=sum_(d<=U)mu(d)log(d)/d,
    h_i=sum_(d in I_i)1/d,
    l_i=sum_(d in I_i)log(d/U)/d.
Choose c_1,c_2 by the exact linear system
    h_1 c_1+h_2 c_2=-A0,
    l_1 c_1+l_2 c_2=-1-B0+A0 log U.
This gives sum a_U(d)/d=0 and sum a_U(d)log d/d=-1.
The two harmonic sums satisfy h_1>=1/2, h_2>=1/4 and are
bounded above by 1. Moreover l_1/h_1<=log 2 and
l_2/h_2>=log 3. Thus the determinant h_1 l_2-h_2 l_1
is at least (1/8)log(3/2), and the matrix and its inverse
are bounded uniformly in U.

The strong principal Mertens bound of Li_66 makes the reciprocal
zeta series and its derivative convergent at 1, with values
0 and 1, respectively. Partial summation of the tails gives
    |A0|+|B0+1| << exp(-c sqrt(log U))
with some smaller positive c. Polynomial log factors are
absorbed by further reducing c. Therefore
    |c_1|+|c_2| << exp(-c' sqrt(log U)).
For beta<1 the actual-abscissa Mertens bound similarly gives
    |c_1|+|c_2| <<_eps U^(beta-1+eps) log(2U)
when beta+eps<1. The factor log U in the system is included.
The remaining eps cases may use the unconditional bound.

For both character-specific choices put D_U=4U,
    b_U=epsilon-a_U*1, K_U=1+sum_d|a_U(d)|.
These agree with the exact arithmetic convolution convention.
Since the coefficients agree with mu on every d<=U,
b_U(m)=0 for m<=U. The distributed correction gives the
unconditional pointwise estimates
    sup_(U,d)|a_U(d)|=O(1), K_U=O(U),
    |b_U(m)|<=C d(m), m>U,
where d(m) is the divisor-counting function. The implied constant
for q=1 includes the bounded initial U range. This is a genuine
improvement over the two isolated, potentially large coefficients.
The earlier mollifiers and their receivers remain unchanged.

On Re s=1/2, partial summation using Li_64, followed by the
block-correction bound, gives
    |A_U(1/2+it)| <<_(chi,eps) (1+|t|) U^(delta+eps),
    A_U(s)=sum_d a_U(d)chi(d)d^(-s).
Indeed each correction block has sum d^(-1/2)=O(sqrt U);
for beta=1 use the bounded coefficients directly. The strong
Mertens estimate gives the parallel unconditional bound
    |A_U(1/2+it)| <<_chi (1+|t|)sqrt U exp(-c sqrt(log U)).
The standard continuation formulas used in Li_64 give
|L(1/2+it,chi)|<<_chi(1+|t|). The bounded twisted residual prefix
of Li_63 applies since the zero principal harmonic moment is
preserved, so
    R_U^inf(s)=sum_m b_U(m)chi(m)m^(-s)=1-A_U(s)L(s,chi)
locally uniformly on Re s>0. The principal pole at 1 is removable.
In particular R_U^inf(rho)=1 at EVERY genuine zero in that half-plane.
The two moments also preserve R_U^inf(1)=0 for q=1.

## Li_69 -- logarithmically growing compact spline and derivative bounds

Put J=4+ceil(log U). Let B_J be the density of the sum of J
independent uniform variables on [0,1/J]. This is a finite
convolution, a nonnegative probability density supported on [0,1],
C^(J-2), with explicit piecewise polynomial formula
    B_J(v)=J^J/(J-1)! sum_(k=0)^J (-1)^k binom(J,k)
                                          (v-k/J)_+^(J-1).
Use the Laplace transform convention
    Bhat_J(z)=integral_0^1 B_J(v)e^(-zv)dv
             =[(1-e^(-z/J))/(z/J)]^J.
It is entire with removable values at 0, nonzero on Re z>0,
and converges locally uniformly to e^(-z/2), since
(1-e^(-w))/w=1-w/2+O(w^2). All derivatives converge locally
uniformly as well.

For 0<=N<=J-2, differentiate N of the uniform factors once
each, obtaining signed measures of total variation 2J.
The remaining convolution contains a density bounded by J.
Hence ||B_J^(N)||_infinity<=J(2J)^N. The derivatives vanish
at support endpoints for these orders. Let
    phi_J(v)=v^(-1/2)B_J(-log v), v>0,
zero outside [1/e,1]. Its Nth derivative on this interval is
(-1)^N v^(-N-1/2) prod_(j=0)^(N-1)(D+j+1/2)B_J(-log v).
All coefficients of the differential polynomial are nonnegative.
Evaluating their derivative majorant at 2J bounds the product
by (3J)^N. Therefore, for N<=J-2,
    ||phi_J^(N)||_1+||phi_J^(N)||_infinity<= C J(C J)^N
with absolute C. Repeated integration by parts in the Fourier
convention exp(-2 pi i xi v) gives
    |hat phi_J(xi)|<=C J(C J/|xi|)^N, xi!=0.

The order grows only logarithmically; no claim is made of one
fixed compact real-analytic window. The Fourier transform of
B_J itself, with frequency exp(-itv), satisfies
    |Bhat_J(it)|<=min(1,2J/|t|)^J.
This permits both a nearly linear divisor cutoff and a height
cutoff proportional to log U. It also removes the fixed-height
penalty asymptotically at every fixed zero.

## Li_70 -- periodic summation gives nearly linear divisor localization

Use the causal residual signal (v real)
    g_U(v)=sum_(m>U) b_U(m)chi(m)m^(-1/2)
                         B_J(v-log(m/U)).
It is zero for v<0, and each finite v involves only finitely
many m. For y=Ue^v the expression is
    H_U(y)=sum_m b_U(m)chi(m) f_y(m),
    f_y(w)=w^(-1/2)B_J(log(y/w))=y^(-1/2)phi_J(w/y).
This is now the residual divisor signal alone, not the
Mangoldt-weighted sum of Li_55.

The literal convolution b_U=epsilon-a_U*1 gives
    H_U(y)=f_y(1)-sum_d a_U(d)chi(d)sum_(k>=1)chi(k)f_y(dk).
For y>e the first term vanishes. Apply Poisson summation on the
q residue classes to the inner sum. Its mean contribution is
r/d times the common integral of f_y; summing over d cancels
it by the harmonic moment for q=1, and it is zero for q>1.
For the remaining Fourier modes use the elementary Gauss-sum
bound |G_chi(l)|<=q and the scaling
    |hat F(l/q)|=(sqrt y/d)|hat phi_J(l y/(qd))|,
F(v)=f_y(dv) extended by zero. Choose N=J-2>=2. Summing
sum_(l!=0)|l|^(-N)<=C and using the derivative bound in Li_69
gives for each d, writing A_d=y/(qd),
    |sum_k chi(k)f_y(dk)-r integral_0^infty f_y(dv)dv|
       <= C q y^(-1/2) J A_d (C J/A_d)^N
       <= C q J^2 y^(-1/2)(C J/A_d)^(J-3).
Poisson is justified by finite smoothness and the absolute
Fourier sum; no estimate on primes or Mobius signs is used here.

Choose a sufficiently large absolute constant A>0 and let
    M_U=ceil(A q D_U J), T_U=log(M_U/U).
For y>=M_U the preceding sum over d yields
    |H_U(y)|<=C q K_U J^2 y^(-1/2)
                        (C q D_U J/y)^(J-3).
In particular, for fixed U this decays at infinity sufficiently
fast to make g_U integrable and square integrable. The omitted
energy is bounded by
    integral_(T_U)^infinity |g_U(v)|^2 dv
       <= C q^2 K_U^2 J^4/M_U * (C/A)^(2(J-3)).
Indeed substitute y=Ue^v and use y>=M_U in the last power factor,
then integrate y^(-2)dy. Since K_U=O(U) and J=log U+O(1),
choosing A large enough makes the right side O_chi(U^(-12)).
The precise exponent 12 is arbitrary; any fixed power saving
can be arranged by the fixed constant A. All claims are
asymptotic for each fixed character, not uniform in conductor.

Define
    G_chi(U)=integral_0^infinity |g_U(v)|^2 dv,
    Gfin_chi(U)=integral_0^T_U |g_U(v)|^2 dv.
We have 0<=G-Gfin=O_chi(U^(-12)), with only U<m<=M_U needed
in Gfin. For fixed q this reduces the earlier O(U^2 log^6 U)
divisor cutoff to O(U log U). The integration length is
O_chi(1+log log(3U)). The omitted tail estimate is unconditional;
it does not bound the surviving finite energy at subpower scale.

## Li_71 -- exact Laplace zero jets and sharp ordinary growth limit

The Laplace transform of g_U initially on Re z>1/2 is
    F_U(z)=integral_0^infinity g_U(v)e^(-zv)dv
           =U^z Bhat_J(z) R_U^inf(1/2+z).
Absolute Fubini there follows from bounded b_U for fixed U
and the compact spline. The preceding time tail gives an
analytic transform on Re z>0, continuous on Re z>=0.
The exact residual identity is holomorphic throughout
Re s>0, including the removable principal pole.
Thus analytic uniqueness extends the identity to Re z>0,
and taking continuous boundary limits extends it to Re z=0.
No symbol truncation or estimate of 1/L at a zero is needed.

At a genuine off-line zero rho=1/2+d+i gamma, d>0, put
z_rho=rho-1/2. Then R_U^inf(rho)=1 exactly, for every U.
Cauchy--Schwarz in the Laplace integral proves
    G_chi(U)>=2d U^(2d)|Bhat_J(z_rho)|^2.
Local uniform convergence of the moving spline gives
    liminf_(U->infinity) G_chi(U)/U^(2d)>=2d exp(-d).
The asymptotic constant has no dependence on the height of
the FIXED zero. The cutoff at which it becomes effective
may depend on that zero. This applies to Gfin as well.

If rho is a zero of multiplicity r0, then R_U^inf(s)-1
vanishes to order at least r0 at rho, since A_U is entire.
For 0<=j<r0,
    F_U^(j)(z_rho) = U^(z_rho) sum_(k=0)^j binom(j,k)
                         (log U)^(j-k) Bhat_J^(k)(z_rho).
Dividing by U^(z_rho)(log U)^j gives a limit e^(-z_rho/2).
On the other hand Cauchy--Schwarz against v^j exp(-z_rho v)
gives
    |F_U^(j)(z_rho)|^2<=G_chi(U)(2j)!/(2d)^(2j+1).
Taking j=r0-1 yields the stronger obstruction
    liminf_(U->infinity)
      G_chi(U)/[U^(2d)(log U)^(2r0-2)]
        >= (2d)^(2r0-1) exp(-d)/(2r0-2)!.
This uses only genuine zero jets, including multiplicity.
It is a lower bound for any fixed off-line zero; no such
zero is asserted to exist.

For the converse envelope use Plancherel on the boundary:
    G_chi(U)=(1/(2 pi))integral_R
           |Bhat_J(it)|^2 |R_U^inf(1/2+it)|^2 dt.
The Mertens estimate in Li_68 yields
    |R_U^inf(1/2+it)|<<_(chi,eps)(1+|t|)^2 U^(delta+eps).
Also integral_R(1+|t|)^4 |Bhat_J(it)|^2dt<<J^5:
split at |t|=4J, use |Bhat_J|<=1 on the inner interval
and (2J/|t|)^J on the outer interval, with J>=5.
Thus, absorbing the logarithmic factor and adjusting eps,
    G_chi(U)<<_(chi,eps) U^(2delta+eps).
Similarly the fixed-character classical strong Mertens
bound yields G_chi(U)<<_chi U exp(-c sqrt(log U)).
Combining the upper envelope with the all-cutoff lower bound
for every fixed off-line zero proves the exact ordinary limit
    lim_(U->infinity) log(1+Gfin_chi(U))/log U=2delta.
The same is true with G_chi. A supremal zero abscissa need
not be attained. If delta=0 the nonnegative liminf and upper
envelope suffice. In particular a cofinal subpower subsequence
of the much shorter Gfin is equivalent to GRH_chi. This is
not an unconditional subpower estimate.

## Li_72 -- exact finite local Gram and logarithmic height receiver

Define the finite matrix
    K_U(m,n)=integral_0^T_U
         B_J(v-log(m/U)) B_J(v-log(n/U)) dv,
    U<m,n<=M_U.
For v_m=b_U(m)chi(m)/sqrt m, expansion gives exactly
    Gfin_chi(U)=sum_(m,n) v_m conjugate(v_n) K_U(m,n).
The matrix is positive semidefinite because it is a Gram
of real shifted functions. Its entries are nonnegative,
and K_U(m,n)=0 whenever |log(m/n)|>=1, since the windows
have disjoint interiors. The explicit finite spline formula
of Li_69 makes these entries elementary integrals of
piecewise polynomials between the shifted knots and the
endpoints 0,T_U. Thus the time-integrated Gram can be
specified without any infinite L-value evaluation or
infinite convolution. The shortening is of the divisor
length, not a claim that dense Gram evaluation takes linear time.

An exact-asymptotic finite spectral counterpart uses the
finite-order taper
    tau_J(w)=1-integral_(-infinity)^(w-1) B_J(v)dv.
It equals 1 for w<=1, 0 for w>=2. Its derivatives through
order N=J-2 obey ||tau_J^(n)||_infinity<=C(2J)^n, n>=1,
by differentiating the spline, and 0<=tau_J<=1.
Set R_U^M(s)=sum_m b_U(m)chi(m)tau_J(m/M_U)m^(-s).
The difference between g_U and the tapered time signal
is supported on v>=T_U. For y>=M_U the relevant Poisson
profile is phi_J(w)(1-tau_J(yw/M_U)). If y/M_U>=2e the
second factor is identically 1 on [1/e,1]; otherwise
its argument scale is at most 2e. The product derivative
bound is therefore C J(C J)^N uniformly over y>=M_U.
As in Li_70, the continuum cancels: changing variables
from k to dk makes the continuous factor common times 1/d.
The epsilon term is zero since tau_J(1/M_U)=1.
Consequently the squared L2 norm of this difference is
O_chi(U^(-12)), enlarging the fixed A to cover the product
derivative constant. By the upper envelope in Li_71 and the
reverse triangle inequality the tapered energy differs
from Gfin by O_chi(U^(-4)).

Plancherel identifies the tapered energy with
    (1/(2 pi))integral_R |Bhat_J(it)|^2
                         |R_U^M(1/2+it)|^2 dt.
The finite polynomial stops at 2M_U. Trivially
|R_U^M|<=C K_U sqrt(M_U), and the high-frequency tail
above H_U=C0 J for a sufficiently large fixed C0 has
bound
    C K_U^2 M_U * [H_U/(2J-1)]*(2J/H_U)^(2J).
This is O_chi(U^(-12)) after choosing C0 large, since
K_U=O(U), M_U=O_chi(UJ), and J=log U+O(1).
Therefore this spectral representation may be integrated
only over |t|<=C0 J=O(log U), with O_chi(U^(-4)) total
difference from Gfin. This is a companion tapered Fourier
energy, not an identity between a hard-truncated time
energy and a hard-truncated Fourier energy. No actual
numerical quadrature or zero certification is performed.

## Li_73 -- unconditional diagonal control and finite-region obstruction

The diagonal of the finite local Gram is
    D_chi(U)=sum_(U<m<=M_U) |v_m|^2 K_U(m,m).
Each K_U(m,m)<=||B_J||_2^2<<sqrt J. To verify the last
bound, use the exact Fourier transform
|Bhat_J(it)|=|sin(t/(2J))/(t/(2J))|^J. For |t|<=J,
the sinc bound <=exp(-c t^2/J^2) before raising to J
gives a Gaussian integral of order sqrt J. For
J<=|t|<=4J the sinc has a fixed supremum strictly
less than one. For |t|>=4J use (2J/|t|)^J and integrate.
Plancherel proves the claimed norm bound.

By Li_68, |b_U(m)|<=C d(m). The elementary divisor bound
d(m)^2<=d_4(m) follows prime-power-wise from
(k+1)^2<=binom(k+3,3), k>=0. Here d_4 counts ordered
factorizations into four factors. Summing triples first gives
sum_(m<=Y)d_4(m)<=Y(1+log Y)^3. Divide into dyadic blocks
between U and M_U to obtain
    sum_(U<m<=M_U) d(m)^2/m
       << (1+log M_U)^3 [1+log(M_U/U)].
Hence for each fixed primitive chi, including q=1,
    D_chi(U)<<_chi (1+log U)^(7/2)(1+log log(3U)).
This bound is unconditional. The distributed normalization
is what removes the large isolated principal coefficients
from the diagonal calculation. It needs no estimates of
the signs of mu on short intervals.

Let O_chi(U)=Gfin_chi(U)-D_chi(U), the real off-diagonal
sum of the explicit local matrix. Since 0<=Gfin and D>=0,
max(0,O)<=Gfin<=D+max(0,O). The exact ordinary growth limit
therefore gives
    lim_(U->infinity) log(1+max(0,O_chi(U)))/log U=2delta.
The necessary and sufficient cofinal subpower criterion
can now be imposed solely on the positive part of the
off-diagonal sum. This is the remaining arithmetic obstacle;
positivity of the Gram does not imply its required upper bound.

There is also a conditional finite-region certificate
with less height loss than Li_65. Since
    Bhat_J(z)=exp(-z/2)[sinh(z/(2J))/(z/(2J))]^J,
the Taylor expansion of the nonzero factor near zero gives
|Bhat_J(d+i gamma)|^2>=c0>0 uniformly for
0<=d<=1/2, |gamma|<=sqrt J, for all sufficiently large J,
with an absolute constant c0 (use log(1+O(|z|^2/J^2))
times J). For eta>0 a genuine zero with
Re rho>=1/2+eta and |Im rho|<=sqrt J would then imply
    Gfin_chi(U)>=2 eta c0 U^(2 eta)-O_chi(U^(-12)).
An explicitly certified upper bound below this threshold,
with certified constants and tail, would exclude that
region. Neither such a finite evaluation nor a new
zero-free region has been established in this batch.

## Remaining frontier and completion signal

KINGS_URH_LOCAL_MOBIUS_OFFDIAGONAL_CANCELLATION:
for every fixed primitive chi, prove
    liminf_(U->infinity) log(1+max(0,O_chi(U)))/log U=0
for the finite local spline Gram of Li_72--Li_73.
This is equivalent to GRH_chi by the exact exponent.
The new unconditional gains are bounded normalization coefficients,
a polylogarithmic diagonal, O(U log U) divisor length,
O(log U) frequency height, and an exact zero-multiplicity
obstruction. The genuinely non-diagonal arithmetic upper
estimate is still open, as is universal analytic coverage.
No RH/GRH/URH proof or new fixed zero-free strip is asserted.

KINGS_URH_LOCAL_MOBIUS_GRAM_STRENGTHENED_B_TIER is the
scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native work pass, final
certification, database admission or binary publication.

## Successor direct Mertens energy chain

[Li_74–Li_78](URH_DIRECT_MERTENS_ENERGY.md) removes moment normalization and spline Gram evaluation from the cofinal receiver, retains the all-cutoff zero-jet obstruction, and isolates direct cumulative Mobius correlations. The fixed-character subpower bound and universal coverage remain open; URH is not proved.
