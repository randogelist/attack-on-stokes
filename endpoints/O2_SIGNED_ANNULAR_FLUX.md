# O2 — signed annular flux localization and conditional receiver

Status: on-paper analytical theorem and reduction, not universal O2
admission. This note uses the original native modal balance and
triad antisymmetry, and does not infer a new PDE solution from the
scalar shell countermodel. All associated Lean candidates require
their matching native work checks.

Fix d>=5, q=d-4, nu>0, a native mean-zero periodic LH path u, and
the usual physical angular radius rho_k=2*pi*|k|. Put z_k=u_hat(k),
A_k=|z_k|. For k,j and l=k-j write

    T(k,j)=2 Re <forceTerm(k,j),z_k>.

The modal equation, Fourier reality and incompressibility give

    T(k-j,-j)=-T(k,j),
    |T(k,j)|<=2 min(rho_k,rho_l) A_k A_j A_l.

The first bound is the native triad involution; the second uses both
the conservative and advective derivative readouts. Each fixed
output row of T is absolutely summable by kinetic Parseval.

## 1. Exact filtered flux and tail energy

For L>0 set

    chi_L(r)=max(0,min(1,2-r/L)).

This is a piecewise-linear Lipschitz spectral multiplier, not a
claim of smoothness at the two cutoff radii. It is one on r<=L,
zero on r>=2L, lies in [0,1], and is 1/L-Lipschitz. Write

    Pi_L=-sum_(k,j) chi_L(rho_k) T(k,j),
    Q_L(k,j)=1/2 (chi_L(rho_l)-chi_L(rho_k)) T(k,j).

The first sum is absolutely convergent at every fixed L and time:
only finitely many output rows occur. The involution yields the
exact identity Pi_L=sum Q_L, and the latter is also absolutely
convergent by the same finite-row bound and its reindexing. Thus
every masked sum below is a genuine convergent sum. In particular,
the full unrestricted unweighted cubic transfer is NOT assumed
absolutely summable.

Set E_L=sum (1-chi_L(rho_k)) A_k² and
D_L=sum (1-chi_L(rho_k)) rho_k² A_k².
These are the actual kinetic and gradient tail energies, finite
respectively at every time and almost every gradient time.

On I=[S,S+1], S>=0, use w=(t-S)^(q+1), A=kineticDefect(q,S,u),
V_L=int_I w D_L. Subtract the finite multiplier energy identity
for chi_L from the exact definition of the physical weighted defect.
Parseval at the same physical time gives

    E_L(S+1)+2nu V_L+A = int_I w' E_L + int_I w Pi_L.      (1)

Here A>=0; no full energy equality is needed.

## 2. Infrared contribution

Let 0<K<=L/4 and let IR contain the triads with at least one of
rho_j,rho_l,rho_k <= K. Define

    B_K=sum_(0<rho_h<=K) rho_h A_h,
    e_(>=r)=sum_(rho_h>=r) A_h²,
    g_(>=r)=sum_(rho_h>=r) rho_h² A_h².

The following estimates are for absolute sums of Q_L on the stated
regions, hence they also bound every further masked subset.

(a) Low advector j. If Q_L is nonzero, at least one of rho_k,rho_l
is >L and at least one is <2L. Since |rho_k-rho_l|<=rho_j<=K,
both are >L-K>=L/2. Also min(rho_k,rho_l)<=2L. The Lipschitz
cutoff bound gives

    |Q_L(k,j)| <= 2 rho_j A_j A_l A_k
                 <= rho_j A_j (A_l²+A_k²).

For fixed j the two high indices are related by an injective shift.
Summing over them spends at most 2 rho_j A_j e_(>=L/2).

(b) Low differentiated input l. Then chi_L(rho_l)=1. Nonzero
cutoff difference implies rho_k>L, hence rho_j>=rho_k-rho_l>L-K.
Use the advective symbol:

    |Q_L(k,j)|<=rho_l A_l A_j A_k
                <=(rho_l A_l/2)(A_j²+A_k²).

Sum at fixed l using j=k-l to spend at most
rho_l A_l e_(>=L/2).

(c) Low output k. Similarly the conservative symbol bounds Q_L
by rho_k A_k A_j A_l, with both other frequencies >L-K.
Sum at fixed k using l=k-j to spend at most
rho_k A_k e_(>=L/2).

Summing the three cases, with overlaps harmless for the absolute
majorant, proves

    sum_IR |Q_L| <= 4 B_K e_(>=L/2)
                   <= (16/L²) B_K g_(>=L/2).           (2)

The final gradient form is asserted only at physical gradient
times. Every preceding finite-energy comparison already holds at
each time. The key gain over unsigned high-frequency estimates
is the low derivative rho_j in case (a), from signed pairing.

## 3. Ultraviolet contribution

Let M>=4L and UV contain triads with maximum radius >=M. A nonzero
Q_L requires at least one of the tested slots k,l to have radius
<2L. If k is that slot, either j or l has radius >=M and the other
has radius >=M-2L>=M/2. The same holds after interchanging k,l.

Use the derivative on the low tested slot, |chi_l-chi_k|<=1, and
the quadratic estimate on the two high amplitudes. Fixing the low
slot and summing injectively as above proves

    sum_UV |Q_L| <= 2 B_(2L) e_(>=M/2)
                   <= (8/M²) B_(2L) g_(>=M/2).          (3)

This includes nonlocal high-high-to-low interactions and does not
assume they vanish.

## 4. All-dimensional growing annulus

Let p=d/2+1 and let L>=4. Choose

    K(L)=(L/4)^(1/p),       M(L)=4 L^((p+1)/2).

Then 1<=K<=L/4 and M>=4L. The finite low-frequency count and
Cauchy-Schwarz, with 2*pi>=1, give for X>=1

    B_X <= X(2X+1)^(d/2) ||u||_2
         <= 3^(d/2) X^p ||u||_2.

Indeed each lattice coordinate lies between -X and X, and the
number of integers in that interval is at most 2X+1.

Define three disjoint masks:
IR as in section 2;
remote = UV minus IR;
annular = neither IR nor UV.
Let Pi_L^ann be the sum of Q_L over the last mask, i.e. all three
radii >K(L) and <M(L). This is an actual finite signed triad sum.
The total flux equals the sum of the three masked fluxes.

On a unit window with ||u||_2²<=kappa, (2) and (3) give a.e.

    |Pi_L-Pi_L^ann|
      <= C_d sqrt(kappa) L^(-1) g_(>=L/2)
      <= C_d sqrt(kappa) L^(-1) D_(L/4),                (4)

where C_d=3^(d/2)(4+2^(p-1)).
The last inequality uses 1-chi_(L/4)=1 on rho>=L/2.
This bound is uniform over all L>=4 and original weak paths.
The growing annulus is not a fixed-ratio locality statement:
K(L)/L tends to zero and M(L)/L tends to infinity.

All masked work is measurable in time by countable summation of
modal continuous terms. The error integrability follows from (4)
and the physical gradient integral; the annular part is a finite
continuous sum. Thus all time integrals used next are genuine.

## 5. Absorb the extreme-frequency errors on a common window

Let lambda_n=2^n, n>=2, V_n=V_(lambda_n), and
V_0,V_1 the same tail quantities at radii 1 and 2. Put

    F_n= int_I w Pi_(lambda_n)^ann - A,
    U_N=sum_(n=2)^N lambda_n^q V_n.

Because D_L>=L² E_L, split at t-S=(q+1)/(nu L²).
On the later part w' E_L<=nu w D_L; on the earlier part use E_L<=kappa
and integrate w'. This gives

    int_I w' E_L <= nu V_L
        + kappa ((q+1)/nu)^(q+1) L^(-2(q+1)).

Insert (4) into (1), drop the nonnegative terminal energy, and
take positive part only of the net signed annular residual F_n:

    nu V_n <= kappa ((q+1)/nu)^(q+1) lambda_n^(-2(q+1))
             + [F_n]_+ + C_d sqrt(kappa) lambda_n^(-1) V_(n-2).

Multiply by lambda_n^q and sum n=2..N. With

    C_0=((q+1)/nu)^(q+1) sum_(n>=2) 2^(-n(q+2)),
    C_1=1+2^q,

the shifted sum is bounded by

    sum_(n=2)^N lambda_n^(q-1) V_(n-2)
       <=4^q (U_N + V_0+2^q V_1)
       <=4^q (U_N + C_1*kappa/(2nu)).

The second inequality follows from the actual weighted kinetic
defect inequality and int w'=1:

    2nu int_I w ||grad u||_2² <= kappa.

Take the late window so that C_d 4^q sqrt(kappa)<=nu/2. This
uses only uniform kinetic depletion, independently of N. We obtain

    (nu/2) U_N <= (C_0+C_1/4) kappa
                      +sum_(n=2)^N lambda_n^q [F_n]_+.  (5)

The extreme separated-frequency terms have thus been absorbed
for every finite N without requiring a finite critical sum first.

## 6. Receiver for O2

Suppose that, for every admissible datum a, every eps>0 and S0>0,
there exists a common finite H>=S0+1 such that every native LH path
has a unit window [S,S+1] inside [S0,H] satisfying

    sup_(N>=2) sum_(n=2)^N lambda_n^q
        [int_I w Pi_(lambda_n)^ann - A]_+ <= eps.       (6)

Name this open nonlinear condition SignedAnnularFluxDepletion.

Choose S0 sufficiently late for the absorption and error margins.
The estimate (5) passes through nonnegative sums to U_infty.

For every rho>=8, there is n>=2 with rho/4<lambda_n<=rho/2
(allow the lower endpoint if desired). On that scale
1-chi_(lambda_n)(rho)=1, so the sum of dyadic tail weights is at
least 4^(-q)rho^q. For rho<8 the critical multiplier rho^q is
bounded by 8^q. Hence, by Tonelli for nonnegative energies,

    int_I w ||u||_(dot H^((q+2)/2))²
        <= 4^q U_infty + 8^q int_I w ||grad u||_2²
        <= (2*4^q/nu)*((C_0+C_1/4)kappa+eps)
                     +8^q*kappa/(2nu).                 (7)

This is the actual extended nonnegative charge. The weight is
at least 2^(-(q+1)) on the final half-window. Given any D>0,
choose kappa and eps small enough to make that half-window integral
strictly below half of (nu/(2D))² with a common strict margin.
The native Q receiver then gives the exact periodic HilbertAdmission
with the correct common-horizon quantifier.

Thus (6) is sufficient for O2. It concerns a finite band of signed
triads at each scale, with a precise defect subtraction; no bound
on the entire unrestricted nonlinear convolution is requested.

## 7. Structural implication and limitation

In the scalar reservoir countermodel of
O2_PARABOLIC_CONCENTRATION_OBSTRUCTION.md, for every fixed window,
sufficiently high shells are all still on their critical plateau.
Their gradient tail is comparable to B² L^(-q), while their kinetic
tail is comparable to B² L^(-(q+2)). The model has A=0. Its exact
tail balance therefore requires integrated positive flux of order
nu B² L^(-q) at high cutoff radii.

If that transfer were assigned exclusively to triads with some
fixed low slot <=K, (2) would give at most order
B_K B² L^(-(q+2)), since B_K is bounded on the fixed window.
This is insufficient by two powers of L. Thus the direct fixed-low
feeding interpretation of that scalar model violates a genuine
native triadic restriction. This does not exclude other scalar
models with cascades through intermediate shells, and is not
a counterexample to NSE or a proof of O2.

The new receiver removes extreme separated-frequency interactions,
not the remaining coherent annular transfers. There is also no
claim that (6) is automatically weaker than critical admission.
The actual quantitative signed-annular residual bound on late
windows is OPEN for d>=5. It is the next substantive target.
