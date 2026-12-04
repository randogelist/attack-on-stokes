# O2 — recent, frequency-truncated signed quartic memory

Status: on-paper localization theorem and remaining nonlinear criterion.
This is not a proof of universal admission. The native modal and capped
receivers are unchanged. No native compiler or certification receipt is
asserted.

This follows O2_SIGNED_TRIAD_MEMORY.md and O2_COMPACT_TIME_NORMAL_FORM.md.
It removes remote time history and sufficiently remote inner convolution
frequencies from the actual signed quartic memory. The resulting errors
are small uniformly in the outer spectral cap and the weak-path family.

## 1. Physical setup and original time window

Fix d>=5, q=d-4, nu>0, an admissible datum a and one native periodic
mean-zero LH path u. Use the actual physical Fourier coefficients
z_h(t), angular radii rho_h=2*pi*|h|, and A_h=|z_h|.
Put e=||u||_2² and g=||grad u||_2², with g read from the original
weak gradient witness. At almost every gradient time, Parseval
identifies g with the nonnegative Fourier gradient sum.

Take S>=2, I=[S,S+1], and define

    kappa(S)=||a||_2² exp(-2nu*(S-2)).

The all-trace kinetic exponential estimate gives e<=kappa on
[S-2,S+1]. The native later-energy inequality, applied at a good
starting time in [S-2,S-1], gives

    int_(S-1)^(S+1) g <= kappa/(2nu).                   (1)

These estimates are uniform over all native paths with the same datum.
There is no assumption that S or S-1 is a good energy restart time.

For x=(k,j), write l=k-j and

    T_x=2 Re <forceTerm(k,j),z_k>,
    Q_x=quarticSupply(x),
    Lambda_x=rho_k²+rho_j²+rho_l²,
    a_x=nu Lambda_x,
    m_R(h)=min(rho_h^q,R^q), R>=1,
    c_R(x)=(m_R(k)-m_R(l))/2.

The native signed trilinear equation on each fixed triad is
T_x'+a_x T_x=Q_x, with the three projected nonlinear replacement
terms as in O2PeriodicTriadEvolution. In particular it admits the
variation-of-constants identity between any two nonnegative traces.

Every zero-slot triad contributes zero: z_0=0 and F_0=0, so its
transfer and all three replacements vanish. We omit these triads.
All remaining radii are at least one. We may restrict any of the
following sums to the all-high mask P_K, where all three radii
exceed a fixed K>=1. The estimates for absolute sums hold with or
without that restriction.

## 2. Temporal localization by finite outer blocks

Let lambda_m=2^m and let T_m be the finite set of nonzero-slot
triads with

    lambda_m <= M_x=max(rho_k,rho_j,rho_l) < 2 lambda_m.

The sets T_m partition the nonzero-slot triads. Choose the fixed
dimension-dependent integer A_d=q+d+3, and define the delay

    tau_m=min(1,A_d*(m+1)/(nu lambda_m²)).

For t in I, t-tau_m is nonnegative and lies in [S-1,S+1].
At every x in T_m the exact native triad identity is

    T_x(t)=exp(-a_x tau_m) T_x(t-tau_m)
          + int_(t-tau_m)^t exp(-a_x(t-r)) Q_x(r) dr.    (2)

The three amplitudes in the inherited term are read at the SAME
time t-tau_m throughout the whole finite outer block. This common
delay is what permits Parseval and Cauchy-Schwarz to be applied
without any time-dependent choice of frequencies.

For an arbitrary finite subset of T_m, the conservative transfer
bound gives

    |c_R T_x| <= (2 lambda_m)^(q+1) A_k A_j A_l.

At fixed j, sum A_k A_(k-j) over k by Cauchy-Schwarz to spend at
most e. Then use the finite lattice count

    #{h:rho_h<2 lambda_m} <= (5 lambda_m)^d

and Cauchy-Schwarz on the j sum. It follows at every time that

    sum_(x in T_m) |c_R T_x|
       <= C_0 lambda_m^h e^(3/2),
    h=q+1+d/2, C_0=2^(q+1)5^(d/2).                    (3)

Here the exponent h is just a scalar, not a lattice index.
The inequality holds for all cap radii R and for any masked subset.

Because a_x>=nu lambda_m²,

    exp(-a_x tau_m)
       <= exp(-min(nu lambda_m²,A_d*(m+1)))
       <= exp(-nu lambda_m²)+exp(-A_d*(m+1)).

Both weighted sums of these two exponentials against lambda_m^h
converge: the first is Gaussian in lambda_m, and the second is
geometric since A_d>h*log 2. Therefore the complete inherited
block sum

    Old_R,K(t)=sum_m sum_(x in T_m intersect P_K)
                  c_R(x) exp(-a_x tau_m) T_x(t-tau_m)

is absolutely convergent at every t in I, and even its absolute
sum is bounded uniformly in t,R,K:

    sum_m sum_(x in T_m intersect P_K)
          |c_R(x) exp(-a_x tau_m) T_x(t-tau_m)|
        <= C_old kappa^(3/2),                         (4)

where

    C_old=C_0 sum_(m>=0) lambda_m^h
                     (exp(-nu lambda_m²)+exp(-A_d*(m+1))) < infinity.

The errors from the old temporal history are thus removed at ALL
outer scales at once. The retained delay tau_m tends to zero as
O((m+1)4^(-m)/nu). This step does not bound the new nonlinear supply.

## 3. Remove remote frequencies inside each replacement

In a triad of T_m the three output radii h of the replacement
forcings F_h are less than 2 lambda_m. Choose the inner cutoff

    M_m=4 lambda_m^(d-1).

The notation M_m refers to this inner cutoff, not the actual
maximum M_x of a triad. In particular M_m>=4 lambda_m.

Split the actual projected forcing, at every such output h, into

    F_h^(near,m)=P_h sum_(p:max(rho_p,rho_(h-p))<M_m)
                                     forceTerm(h,p),

    F_h^(far,m)=F_h-F_h^(near,m).

The near sum is finite. The far sum is the actual complementary
series, absolutely convergent at fixed h by kinetic Parseval and
the conservative forcing bound. This is not a new truncated PDE:
both forcings are read from the same original physical velocity.

Whenever max(rho_p,rho_(h-p))>=M_m, the triangle inequality and
rho_h<2 lambda_m<=M_m/2 imply both input radii are >=M_m/2.
Projection is a contraction. Therefore

    |F_h^(far,m)| <= rho_h e_(>=M_m/2)
                  <= (4 rho_h/M_m²) g                  (5)

at every good gradient time. The first inequality holds at every
time, by row Cauchy-Schwarz; the second is the elementary spectral
gradient tail estimate. Measurability and finite-slab integrability
also follow from the finite near part and the actual forcing.

Define Q_x^(near,m) and Q_x^(far,m) by using these forcings in
each of the three replacement terms of the native quarticSupply.
Real trilinearity gives the exact identity

    Q_x=Q_x^(near,m)+Q_x^(far,m).

The near term uses only finitely many Fourier coefficients at
each block and time. No sign has been discarded by this split.

For each replacement in Q_x^(far,m), the other two named slots
uniquely determine x. Consequently their two-amplitude sum over
T_m is bounded by

    (sum_(rho_h<2 lambda_m) A_h)^2 <= 5^d lambda_m^d e.

Use the trilinear bound |C_k(X,Y,Z)|<=2 rho_k |X||Y||Z|,
the inequality |c_R|<=(2 lambda_m)^q, and (5).
Summing the three replacements gives, a.e. in time,

    sum_(x in T_m) |c_R(x) Q_x^(far,m)|
      <= C_far lambda_m^(q+d+2) e g / M_m²,           (6)

with the nonsharp C_far=3*2^(q+5)*5^d. The same holds for
any subset of T_m, so it also holds on P_K.

## 4. A uniform integrated error from the far inner frequencies

Let w be any measurable translated time weight on I with
0<=w<=1. Both the old one-ended moment weight and the previous
compact-time polynomial weight have this property.

Use Tonelli for nonnegative absolute values in (6). Because
a_x>=nu lambda_m², for each r in [S-1,S+1] the integral of
exp(-nu lambda_m²(t-r)) over the eligible t>=r is at most
1/(nu lambda_m²). Hence

    sum_(x in T_m intersect P_K) int_I w(t)|c_R(x)|
          int_(t-tau_m)^t exp(-a_x(t-r))
                                  |Q_x^(far,m)(r)| dr dt
      <= (C_far/nu) lambda_m^(q+d) kappa/M_m²
                                      * int_(S-1)^(S+1) g.

The power q+d equals 2d-4. Our choice M_m=4 lambda_m^(d-1)
therefore gives

    sum_(m>=0) lambda_m^(q+d)/M_m² = (1/16) sum_m 4^(-m)
                                    = 1/12.

Using (1), the sum of ALL these absolute integrated remote
contributions is bounded by

    C_far kappa²/(24 nu²).                             (7)

This is uniform in R,K, the path and the chosen admissible time
weight. It uses only physical kinetic and gradient energies.
It justifies the indicated interchange of nonnegative sums and
integrals for this remote part. No such assertion is made for
the unrestricted absolute quartic series.

## 5. Exact localized signed memory and error

Define the remaining signed local cluster at block m by

    L_R,K,m(S,u;w)=sum_(x in T_m intersect P_K)
        int_I w(t)c_R(x)
           int_(t-tau_m)^t exp(-a_x(t-r)) Q_x^(near,m)(r) dr dt.

This is a finite sum of signed time integrals. In particular the
positive part is NOT taken on the individual replacements or
inner convolution terms.

At each fixed R, the actual original cap-difference series
sum_x |c_R(x) T_x(t)| has a time-uniform bound on I: let
ell_R(h)=R^q-m_R(h), supported on finitely many outputs, and
use the signed involution and the row kinetic estimate to get

    sum_x |c_R(x) T_x(t)|
       <= 2 e(t)^(3/2) sum_h ell_R(h) rho_h.

By (2) and (4), the full recent time-integrated signed memory
terms have an integrable absolute sum at fixed R. The far inner
terms have an integrable absolute sum by (7). Subtracting these
two series term by term proves that the localized near memory
terms also have an integrable absolute sum at each fixed R.
Thus

    L_R,K(S,u;w)=sum_(m>=0) L_R,K,m(S,u;w)

is a legitimate signed sum of the time-integrated terms.
This conclusion does not claim uniform absolute summability
of the instantaneous local quartic source as R increases.

For the actual all-high cap work the exact decomposition is

    int_I w highCapWork(R,K,u)
          = L_R,K(S,u;w) + Error_R,K(S,u;w),

where

    |Error_R,K| <= C_old kappa^(3/2)+C_far kappa²/(24nu²). (8)

Indeed the error is the sum of the inherited part and the
far-inner recent memory. Equations (4) and (7) bound their
absolute integrated sums. The same identity without P_K
applies to the full cap work W_R.

This is a genuine uniform spatiotemporal localization of the
signed memory. It retains all three projected replacements,
the original damping rate, and the actual native trajectory.

## 6. The bounded outer prefix also depletes uniformly

There is a further uniform estimate on every finite outer prefix,
without any new signed cancellation. At each h,

    |F_h^(near,m)| <= rho_h e,

by the same fixed-row convolution bound. Repeat (6) with g*4/M_m²
replaced by e. One obtains

    sum_(x in T_m) |c_R(x) Q_x^(near,m)|
        <= C_prefix lambda_m^(q+d+2) e²,

where C_prefix=3*2^(q+3)*5^d suffices. For each t, the recent
time kernel has integral at most 1/(nu lambda_m²). Since the
observation interval has length one and w<=1, this gives

    sum_(m<=N) |L_R,K,m(S,u;w)|
       <= (C_prefix/nu) kappa² sum_(m<=N) lambda_m^(q+d)
       <= (C_prefix/[nu*(1-2^(-(q+d)))])
                       kappa² lambda_N^(q+d).           (9)

Take the common deterministic moving prefix

    N(S)=floor(nu*(S-2)/((d-2)*log 2)).

Because q+d=2(d-2), (9) now becomes

    sum_(m<=N(S)) |L_R,K,m|
         <= C_move ||a||_2^4 exp(-2nu*(S-2)),

with C_move=C_prefix/[nu*(1-2^(-(q+d)))]. This tends to zero
uniformly in R and all paths with datum a. No nonlinear
regularity criterion is assumed for this conclusion.

Combining (8) and (9) isolates the entire potentially
nonvanishing contribution in

    L_R,K^tail = sum_(m>N(S)) L_R,K,m.

Every remaining outer block has radius >=2^(N(S)+1), and
its recent time interval has length

    tau_m <= (A_d/nu)*(N(S)+2)*4^(-N(S)-1),

because (m+1)4^(-m) decreases. Its inner frequencies are
below M_m=4*2^(m(d-1)). Both the outer and inner sets are
finite at each fixed block. The number of remaining blocks
is infinite; this is not a finite global cutoff.

Thus neither old time memory, fixed finite outer modes,
nor extreme inner ultraviolet interactions are needed in
the remaining quantitative upper estimate.

## 7. Exact receiver and limits of the result

Use the native one-ended weight w=momentWeight(q,1,t-S).
Let V_R and A be its original capV and kineticDefect.
For fixed K>=1, the necessary additional nonlinear input
for this receiver can now be taken to be

    L_R,K^tail(S,u;w)-R^q A <= eta nu V_R + eps.         (10)

It must hold with precisely the quantifiers of CappedHighDepletion:
for each admissible a a common eta in [0,1); for every eps>0 and
late lower bound S0>=2, a common finite H>=S0+1; every actual
native path with datum a has ONE unit window [S,S+1] in [S0,H]
on which the inequality holds for cofinal caps R>=1.

The uniform errors (8) and (9) tend to zero independently of R.
Choosing S0 sufficiently late and splitting eps into two halves
shows that (10) implies CappedHighDepletion. Conversely the
same identity and error bound show that CappedHighDepletion
implies this localized condition, after the same late-window
error adjustment. In this precise quantitative sense this is a
localization of the old remaining premise, not a claim of a
strictly weaker regularity criterion.

Alternatively take the compact-time weight from the preceding
normal-form note, the full cap work (omit P_K), and the actual
compact defect A_w. The same error estimate applies in that
receiver. The chosen cap and time weight must be consistent
on both sides of the inequality. We do not identify the two
different weighted defects.

The original static quartic obstruction remains compatible
with this result: it lies in recent local interactions.
The only remaining substantive estimate is (10), concerning
signed short-time correlations at unbounded outer scales.
It has not been proved. Neither the finite block sizes nor
the shrinking time lengths alone imply summability of their
signed contributions.

No compiler execution, provider pin adoption, branch change
or promotion of evidence is performed by this note.
