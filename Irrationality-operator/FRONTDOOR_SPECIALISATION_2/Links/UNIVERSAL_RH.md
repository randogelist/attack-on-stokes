# KINGS_LINKS_UNIVERSAL_RH

Branch: main. B-Tier analytical work; not native-verified.
Mathematical donor: 87645645881eeddd30ea3951b59fef1b6647e087.
Publication base: a7b23268df2582f6c9b6383b19c3e0102269c23e.
Scope: Li_22--Li_26, additive to Links; focus on the Universal RH sector.
Workflow observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
No provider-pin adoption, Lean work, or change of the frozen project goal.

## Exact scope and analytic realization

The literal project definition in
langlands-assembly/LanglandsAssembly/UniversalGrandRHBridge.lean is

    UNIVERSAL_RH_PLUS U :=
      forall L : U.Object, forall rho : C,
        U.nontrivialZero L rho -> rho.re = 1/2.

UniversalCompletedLFamily is an abstract carrier (Object, nontrivialZero).
It does not itself specify entire functions, Euler products, completions,
strip bounds, or a zero-preserving realization. Universal RH for an arbitrary
such carrier is not a theorem.

For each object under consideration, require a nonzero entire function
F_L(s) with exact zero-set correspondence to the literal nontrivialZero
predicate, zeros in 0<=Re(s)<=1, and symmetry of the zeros under
rho -> 1-conjugate(rho), with multiplicities. For the Cayley-radius
criterion the order bound is not necessary. For the positive-real-part
criterion below additionally require order <=1 and a reflected functional
equation F_L(s)=epsilon_L conjugate(F_L(1-conjugate(s))), |epsilon_L|=1.
Use the usual entire completion of primitive Dirichlet L-functions, including
the polynomial pole-removal factor for the primitive principal character.
The analytic realization of every desired universal object remains a
separate obligation. A Dirichlet result alone is not Universal RH.

## Li_22 — exact undeformed Dirichlet recovery

Keep the original FDSP2 code and denominators
d_j=b^(3^(j+1))+1, b>=2, and a_j=c_j/d_(j+1). For a single-digit edit
c+ and c- in the admissible binary cube {1,2}^N, changing digit j by 1,

    d_(j+1) (Ldeformed_(chi,k)(c+) - Ldeformed_(chi,k)(c-))
      = L(chi,2k+2j+3).

Thus even one chosen digit supplies an entire cofinal odd-value sequence.
For a Dirichlet series L(s)=sum_n A(n)n^(-s) absolutely convergent
at some real s0, recover A(n) recursively from any unbounded sequence
of recovered real odd arguments s. Once A(1),...,A(n-1) are known,

    A(n)=lim_(s->infty) n^s (L(s)-sum_(m<n) A(m)m^(-s)).

The remainder is bounded in absolute value by
    n^s0 (n/(n+1))^(s-s0) sum_(m>n)|A(m)|m^(-s0)
for s>=s0. This proves unique exact recovery of the original coefficients.
Knowing them gives L and all its derivatives in the absolute-convergence
half-plane. Completion then determines the original analytic germ, not an
unrelated positive representation.

One-code variant: write y_k=Ldeformed_(chi,k)(c), l_k=L(chi,2k+1)
on k>=1. On bounded sequences define
    (S_c l)_k=sum_j a_j l_(k+j+1).
Li_01 gives 0<=a_j<=1/d_j, and d_j>=2^(j+2), so ||S_c||<=1/2.
Hence
    l=(I+S_c)^(-1)y=sum_(r>=0)(-S_c)^r y.
After terms r=0,...,M the uniform remainder is <=2^(-M)||y||_infty.
This gives undeformation from a known code and its own complete
coordinate array, without needing a second code. For general
absolutely-convergent Dirichlet series start far enough to the right.
Analytic or infinite-series recovery is not a claim that the recovered
values are finite algebraic expressions in the original King field.

## Li_23 — exact Cayley growth and horizontal zero defect

Fix one F=F_L satisfying the strip and reflection assumptions above.
For real tau, set a=3/2 and
    s_tau(w)=1/2+i tau+a(1+w)/(1-w)
            =2+i tau+3w/(1-w).
The open disk maps bijectively to Re(s)>1/2. F(2+i tau) is nonzero.
Let H_tau(w)=F'(s_tau(w))/F(s_tau(w)) as an analytic germ near 0,
    H_tau(w)=sum_(m>=0) A_m(tau) w^m.
The logarithmic derivative is meromorphic with a genuine simple pole
of positive integer residue at each zero of F. The Cayley map has
nonzero derivative at each interior point, so these poles cannot cancel.

For rho=beta+i gamma with beta>1/2 write d=beta-1/2.
Its pole lies at
    w_rho=(rho-(2+i tau))/(rho+1-i tau).
Consequently
    |w_rho|^(-1) =
      sqrt(((a+d)^2+(gamma-tau)^2)/
           ((a-d)^2+(gamma-tau)^2)).
No pole occurs for Re(rho)<=1/2 inside this disk. The Taylor radius
is at least 1 if there are no interior poles; otherwise it is the
distance to the closest interior pole. This follows from meromorphic
continuation of the exact germ throughout the disk and nonremovability
of the closest pole. Cauchy--Hadamard therefore gives

    R(tau):=max(1,limsup_m |A_m(tau)|^(1/m))
      = sup({1} union {|w_rho|^(-1): beta>1/2}).

For fixed rho the right-hand ratio is maximized at tau=gamma and
continuous in tau, so the supremum is unchanged by restricting tau
to rationals. Let
    delta(F)=sup({0} union {|Re(rho)-1/2|: F(rho)=0}),
    R(F)=sup_(tau in Q) R(tau).
By reflection and the increasing continuous map d -> (a+d)/(a-d),

    R(F)=(3/2+delta(F))/(3/2-delta(F)),
    delta(F)=(3/2)(R(F)-1)/(R(F)+1).

The unconditional strip assumption gives 1<=R(F)<=2. For a single
fixed center tau=0, RH(F) iff limsup_m |A_m(0)|^(1/m)<=1.
For the universal family with exact analytic realization, set
delta_U=sup({0} union {delta(F_L): L in U}),
R_U=sup({1} union {R(F_L): L in U}). The same monotone formula
holds, and UNIVERSAL_RH_PLUS U iff R_U=1 iff delta_U=0.
This uses no order-one factorization, merely the analytic realization
and exact zero coverage. It is an identity for the horizontal
defect, not a proof that it is zero.

## Li_24 — positive log derivative and finite coefficient obstructions

Assume now the order <=1 and reflected functional equation hypotheses.
Center F at 1/2. Hadamard genus-one factorization gives a logarithmic
derivative of the form B + m0/z + sum_(lambda !=0)
(1/(z-lambda)+1/lambda), with zeros counted with multiplicity and
sum |lambda|^(-2)<infty. The real parts of 1/lambda are absolutely
summable because the horizontal parts of all lambda are bounded.
They cancel in the reflected pairs lambda,-conjugate(lambda).
The real parts of 1/(z-lambda) converge absolutely for fixed z
away from the zeros, for the same bounded-horizontal-part reason.
On the imaginary axis at any nonzero value of F the reflected
functional equation makes F'/F purely imaginary; the paired real
terms and central-zero term cancel there. Thus Re B=0. Returning
to the original coordinates yields

    Re(F'(s)/F(s))=sum_rho (Re(s)-Re(rho))/|s-rho|^2.

In particular it is nonnegative for Re(s)>1 and, under RH(F), for
Re(s)>1/2. It is strictly positive in these regions if there are
zeros. Conversely a pole in Re(s)>1/2 forces a negative real part
immediately to the left of the pole, still inside that half-plane;
reflection excludes the left-side zeros as well. This is the
classical log-derivative positivity criterion (for xi, see
J. C. Lagarias, Acta Arithmetica 89 (1999), 217--234,
doi:10.4064/aa-89-3-217-234), not a newly discovered RH proof.

If RH(F) holds, H_tau on the unit disk has nonnegative real part.
Fourier coefficient integration on the circle |w|=r<1 gives
    A_m(tau) r^m =
      2 integral_0^(2pi) Re H_tau(r exp(i t)) exp(-i m t) dt/(2pi)
for m>=1. Taking absolute values, using positivity, the mean value
property, and r->1 gives
    |A_m(tau)| <= 2 Re A_0(tau), m>=1.
Conversely these bounds at even one fixed center imply Taylor radius
>=1 and hence RH(F) by Li_23. Thus RH(F) is equivalent to boundedness
of the sequence A_m(0), and also to the sharp inequalities above.

Define Hermitian Toeplitz matrices with entries c_(i-j),
c_0=2 Re A_0, c_m=A_m for m>0, c_(-m)=conjugate(c_m).
Under RH these are PSD by integrating the squared modulus of a
trigonometric polynomial against 2 Re H_tau(r exp(it)) and passing
r->1. Conversely all PSD matrices imply the two-coordinate
principal-minor bounds |A_m|<=c_0, which already imply RH.
In particular if an off-line zero exists, some finite matrix fails
even a two-coordinate principal minor. All finite coefficients are
determined from the original L-germ by Li_22; one need not know zeros
to formulate this test. Finite checks alone do not prove all bounds.
Unconditionally on the strip/order/reflection assumptions, H_tau(w/2)
has nonnegative real part for |w|<1 (s_tau(w/2) lies in Re(s)>1);
the same argument gives |A_m(tau)|<=2^(m+1) Re A_0(tau).
The improvement from exponential factor 2 to factor 1 is the live task.

## Li_25 — explicit primitive Dirichlet prime-kernel criterion

For a primitive Dirichlet character chi, use the absolute Euler-product
log derivative for Re(s)>1:
    -L'(s,chi)/L(s,chi)=sum_(n>=2) Lambda(n)chi(n)n^(-s).
For m>=1 define the polynomial
    Q_m(x)=sum_(ell=1)^m binom(m-1,ell-1)(-x)^ell/ell!,
Q_0(x)=1. The generating function
    exp(-x w/(1-w))=sum_(m>=0)Q_m(x)w^m
follows by expanding the exponential and (1-w)^(-ell).
Thus the prime-side Taylor coefficient at center 2+i tau is

    B_(chi,m)(tau)=sum_(n>=2) Lambda(n)chi(n)n^(-2-i tau)
                              Q_m(3 log n).

This is absolutely convergent for every fixed m. Termwise
coefficient extraction follows by uniform absolute convergence on
a sufficiently small closed circle |w|<1/2, mapped into Re(s)>1.
For the primitive principal character (q=1), use
    Bcorr_(chi,m)(tau)=B_(chi,m)(tau)
      - integral_1^infty x^(-2-i tau)Q_m(3 log x) dx.
For nonprincipal characters use Bcorr=B. The subtracted integral
is the coefficient of 1/(s_tau(w)-1), accounting for the pole of zeta.
At tau=0 its coefficient is 1 for m=0, and -3(-2)^(m-1)
for m>=1, from (1-w)/(1+2w).

For nonprincipal primitive chi the completion log derivative is
    1/2 log(q/pi) + 1/2 psi((s+parity)/2) - primeSum(s).
For the principal completion xi, it is
    1/s+1/(s-1)-1/2 log pi+1/2 psi(s/2)-primeSum(s).
After the above pole correction, the remaining archimedean part
is holomorphic on Re(s)>1/2. Its Cayley Taylor coefficients C_m
therefore have limsup |C_m|^(1/m)<=1. We have A_m=C_m-Bcorr_m
as a genuine germ at the safe center.

Subexponential-growth sequences form a linear subspace, where
subexponential means limsup |u_m|^(1/m)<=1, equivalently
for every epsilon>0, |u_m|=O((1+epsilon)^m).
Hence the exact arithmetic criterion for each primitive chi is

    GRH_chi iff
      forall epsilon>0,
        |Bcorr_(chi,m)(0)|=O_{chi,epsilon}((1+epsilon)^m).

No uniform constant across moduli or different objects is required.
For other universal objects a corresponding absolute log-derivative
series, completion and pole/archimedean control are separate inputs.

Quantitative finite coefficient approximation: for integer N>=2
with log N>=(m+1)/2 the function log(x)^k/x^2 is decreasing on
[N,infty) for k<=m+1. For m>=1,
    |sum_(n>N) Lambda(n)chi(n)n^(-2-i tau)Q_m(3 log n)|
    <= sum_(ell=1)^m binom(m-1,ell-1) 3^ell/ell!
             integral_N^infty (log x)^(ell+1)/x^2 dx.
For integer k>=0, this integral is
    k!/N * sum_(j=0)^k (log N)^j/j!.
For m=0 use the k=1 case directly. This proves a finite
truncation error for each coefficient, but does not uniformly
control its growth in m. The alternating polynomial requires
cancellation not supplied by positivity of the original moments.
These are related to the classical positive-real-part and Li-type
criteria; no literature priority claim is made.

An equivalent analytic route for primitive chi is to show local
boundedness in Re(s)>1/2 of the corrected finite Euler sums
    E_X(s)=sum_(2<=n<=X) Lambda(n)chi(n)n^(-s)
            - 1_(q=1) integral_1^X x^(-s) dx.
They are holomorphic there and converge on Re(s)>1. Local boundedness,
Montel compactness and the identity theorem give a holomorphic
extension of the corrected logarithmic derivative, hence GRH
by Li_23. Conversely the standard GRH prime summatory error,
or the stronger explicit hypothesis
    sum_(n<=X) Lambda(n)chi(n)-1_(q=1)X
          = O_{chi,eps}(X^(1/2+eps)) for all eps>0,
gives local uniform convergence by partial summation.
This is the genuine analytic bound to attack, not a consequence
of knowing the exact coefficients. In particular, uncorrected
finite Euler sums plus the principal 1/(s-1) factor have an
artificial uncanceled pole at s=1, and cannot be positive analytic
approximants throughout the critical right half-plane.

## Li_26 — positive moment obstruction and exact remaining frontier

The previous King Hausdorff/Hankel positivity is not a zero-sensitive
condition. To test its limitations explicitly, choose 0<d<1/2,
a=log 2, C=2 cosh(a d), and put
    P(s)=1+C*2^(1/2-s)+2^(1-2s),
    F_bad(s)=xi(s) 2^(s-1/2) P(s).
The additional entire factor equals
    2^(s-1/2)+2^(1/2-s)+C.
It is reflected about 1/2 and has zeros
    s=1/2 +/- d + i(2k+1)pi/log 2, k in Z.
Thus F_bad is entire of order <=1, has the reflected functional
equation and all zeros in the critical strip, but has off-line zeros
regardless of the unknown RH status of xi. The Dirichlet series
zeta(s)P(s) has positive bounded coefficients and infinite support.
Every King-weighted moment measure for this series has strictly
positive Hankel matrices and positive Cauchy-transform imaginary part.
Nevertheless its completed log-derivative Cayley germ has
R(F_bad)>1 by Li_23. This is a counterexample to the GENERIC
positive-coefficient/moment route, not a counterexample to RH:
P is an artificial factor, and F_bad is not asserted to belong to
any intended automorphic or admissible universal L-family.

King field independence likewise cannot be used as if it were a
growth estimate. The undeformed odd values and all fixed Taylor
coefficients of the countable primitive Dirichlet family can be
included in one countable base field. The original King target
is a statement of transcendence degree over such a field; it
does not state inequalities or growth bounds on the base constants.
This is a specific missing inference, not a logical proof that
no future arithmetic use of King can ever establish RH.

The exact open analytical obligation is
    KINGS_CAYLEY_PRIME_SUBEXPONENTIAL
for actual admissible L-objects: prove the Li_25 bound (and its
correct general-object analogue) independently of RH, or prove
the Li_24 sharp boundedness of the actual zero-sensitive germ.
In addition, construct the exact analytic/zero realization of
the universal carrier for all admitted objects, not just Dirichlet.
Once these are supplied, Li_23 gives delta_U=0, the existing
Cayley identity package gives its zero-line sector, and Li_19
eliminates the corresponding fixed defect contribution to Links.
The one-point, affine and Goldbach obligations remain separate.

Evidence: paper derivations and an explicit diagnostic example.
No unconditional GRH or Universal RH, no Lean source, compiler
assignment, request, polling, local Lean/Lake/kernel audit,
native work pass, final certification, database admission or
theorem-binary publication. All prior King, Links, Master and
Royal Court targets and evidence remain preserved.

## Successor Riesz–Laguerre chain

[Li_27–Li_31](URH_RIESZ_LAGUERRE.md) preserves the actual zero obstruction under King weighting, identifies the exact smoothed arithmetic energy threshold and gives a Laguerre Hilbert-space readout. The critical-energy provider and universal analytic coverage remain open.
