# UNIVERSAL_RH_GOLDBACH_MAJOR_ARC_CLOSURE — B-Tier derivation

Status: conditional on Universal RH-plus with literal Dirichlet coverage.
The major-arc term is derived with a uniform power-saving error. The signed
minor-arc certificate remains open. This is a supporting Goldbach investigation;
the repository's frozen MMSM/GGH goal is unchanged.

## 1. Scope and classical inputs

At the pinned project baseline b149271781fd8e6485163418dead38905854b8a4, the module
langlands-assembly/LanglandsAssembly/UniversalGrandRHBridge.lean defines
UNIVERSAL_RH_PLUS U for a family U of abstract completed-L objects. To use
it here, require exact zero-preserving coverage of every primitive Dirichlet
L-function (including conductor one). Under this coverage Universal RH-plus
implies literal Dirichlet GRH. Coverage is not automatic for an arbitrary U;
it is an explicit family-realization requirement. No new axiom is declared.

Classical Dirichlet explicit formula under GRH gives, uniformly in all
characters mod q and x >= 2,

    theta(x,chi) = sum_{p<=x} log(p) chi(p)
                 = 1_{chi principal} x + O(sqrt(x) log^2(qx)).

The uniform von Mangoldt estimate follows by truncating the explicit formula
and summing reciprocal zero ordinates using the standard zero count; remove
proper prime powers and the local factors of imprimitive characters to pass
to theta. The estimate is an established conditional theorem, not a
consequence of the fixed-character AHVRPNT convergence alone.
For explicit large-range versions see Theorem 4.3 / Corollary 4.4:
https://academic.oup.com/qjmath/article/74/4/1505/7240642 .
For the usual uniform statement and derivation see Theorem 6.1:
https://kokunoyumeto.github.io/open-math-courses-public/courses/NT-DIRL/NT-DIRL-08.html .

Hardy--Littlewood's conditional exceptional-set theorem also yields
E(X) = O_epsilon(X^(1/2+epsilon)) under Dirichlet GRH, where E counts even
4<=N<=X having no two-prime representation. This is an independent serious
consequence of covered Universal RH, not closure of every individual N.
Reference: Hardy and Littlewood, Acta Math. 44 (1923), 1--70; survey
Bhowmik and Grimmelt, Analysis Mathematica 52 (2026), 767--808:
https://doi.org/10.1007/s10476-026-00191-z .

## 2. Actual prime sum and major arcs

For even N>=4 write e(t)=exp(2*pi*i*t) and

    S_N(alpha) = sum_{p<N prime} log(p) e(alpha p),
    G(N) = integral_T S_N(alpha)^2 e(-N alpha) d alpha.

The integral is exactly the ordered weighted prime-pair count, so G(N)>0
is equivalent to a Goldbach representation. Prime powers do not occur.

Choose Q=floor(N^(1/16)); define M as the union of arcs on R/Z centered at
reduced a/q, q<=Q, with radius Q/N, and m as its complement. For sufficiently
large N the arcs are disjoint since 2Q/N<1/Q^2, and their total measure is
O(Q^3/N).

For alpha=a/q+beta, expand e(au/q) on the unit group mod q:

    c_chi(a,q) = (1/phi(q)) sum_{u mod q unit} e(au/q) conj(chi(u)).

Parseval on this group gives sum_chi |c_chi|^2=1, and hence
sum_chi |c_chi|<=sqrt(phi(q)). The principal coefficient equals
mu(q)/phi(q). The primes dividing q contribute at most log q.

Using Stieltjes partial summation with the uniform theta estimate, for
each character,

    sum_{p<N} chi(p) log(p) e(beta p)
      = 1_{chi principal} V_N(beta)
        + O(sqrt(N) log^2(N) (1+N|beta|)),
    V_N(beta) = integral_0^N e(beta t) dt.

Here N is even so the boundary prime p=N is absent. The error follows
by integrating the derivative 2*pi*i*beta against the centered cumulative
prime sum; the same bound holds at the endpoint and uniformly for q<=Q.
For t<2 the elementary bounded contribution is absorbed. Thus

    S_N(a/q+beta) = (mu(q)/phi(q)) V_N(beta) + O(R),
    R = sqrt(N) Q^(3/2) log^2 N,

uniformly on these arcs, including q=1. The factor sqrt(q) before bounding
by sqrt(Q) is the l1 bound on c_chi; this step genuinely consumes the
conductor-uniform GRH prime estimate.

## 3. Complete major-arc contribution

Let A_N = Re integral_M S_N(alpha)^2 e(-N alpha) d alpha.
The error on replacing S_N by its displayed main term is bounded by

    O((Q^3/N)(N R+R^2))
     = O(sqrt(N) Q^(9/2) log^2 N + Q^6 log^4 N).

For Q=floor(N^(1/16)) this is O(N^(25/32) log^2 N +
N^(3/8) log^4 N), hence smaller than N^(63/64).

Summing main terms over reduced fractions gives

    A_N = J_N(Q) sum_{q<=Q} mu(q)^2 c_q(N)/phi(q)^2
            + O(sqrt(N) Q^(9/2) log^2 N + Q^6 log^4 N),
    J_N(Q) = integral_{|beta|<=Q/N} V_N(beta)^2 e(-N beta) d beta.

The Ramanujan sum c_q(N) is real and invariant under sign of N.
The singular integral is real by conjugation symmetry.
Fourier inversion of 1_[0,N]*1_[0,N] at N gives the full integral N.
Since |V_N(beta)|<=min(N,1/(pi|beta|)), its omitted tails are O(N/Q).
Therefore J_N(Q)=N+O(N/Q).

To justify uniform completion of the singular series, note that only
squarefree q contribute, |c_q(N)|<=gcd(q,N), and phi(q)>=c q^(7/8) for
an absolute c>0. The latter follows primewise for sufficiently large
primes, absorbing finitely many smaller factors into c.

    sum_{q>Q} mu(q)^2 |c_q(N)|/phi(q)^2
      <= C Q^(-1/2) sum_{q>=1} gcd(q,N)/q^(5/4)
      <= C Q^(-1/2) zeta(5/4) sum_{d|N} d^(-1/4)
      <= C' Q^(-1/2) tau(N).

The second inequality uses gcd(q,N)<=sum_{d|q,d|N} d and q=d*m.
The same reasoning bounds the absolute complete series by O(tau(N)).
Using tau(N)=O_epsilon(N^epsilon) with epsilon=1/64 gives

    A_N = N S(N) + O(N^(63/64)),

uniformly along sufficiently large even N under Dirichlet GRH. Here
S(N) denotes the singular series, distinct from the exponential sum:

    S(N) = sum_{q>=1} mu(q)^2 c_q(N)/phi(q)^2
         = 2 C_2 product_{p|N,p>2} (p-1)/(p-2),
    C_2 = product_{p>2} (1-1/(p-1)^2)>0.

The Euler product follows from squarefree multiplicativity: the local
factor is 1+1/(p-1) when p divides N and 1-1/(p-1)^2 otherwise.
For even N the factor at 2 is 2. Thus S(N)>=2 C_2.

## 4. Sole asymptotic arithmetic frontier

Define the signed minor-arc contribution and normalized defect

    I_N = Re integral_m S_N(alpha)^2 e(-N alpha) d alpha,
    B_N = -I_N/(N S(N)).

The exact finite identity is G(N)=A_N+I_N. Under the covered Universal RH,

    G(N)/(N S(N)) = 1-B_N+O(N^(-1/64)).

OPEN: UNIVERSAL_RH_BINARY_MINOR_ARC_CERTIFICATE

    limsup_{N->infty, 2|N} B_N < 1.

Equivalently, for some eta>0 and all sufficiently large even N,
I_N >= -(1-eta) N S(N). This is a one-sided signed bound, much weaker
than a requirement I_N=o(N), or a full Hardy--Littlewood asymptotic.
It is equivalent under covered Universal RH to a uniform positive lower
bound for G(N)/(N S(N)) on a tail. This is stronger than eventual
pointwise Goldbach, not a proved consequence of Universal RH.

The certificate yields, eventually, G(N)>=(eta/2) N S(N)>0.
The all-range conclusion additionally requires finite-base overlap.
One may use the published computation through 4*10^18
(https://sweet.ua.pt/tos/bib/4.12.html) if an effective analytic threshold
lies in that range (or verify any intervening finite range). No explicit
threshold is claimed here.

An exact all-range alternative, independent of asymptotic error constants,
is the single certificate I_N > -A_N for every even N beyond a verified
finite base. This is equivalent to Goldbach on that range, so is a
reformulation, not an easier theorem. The quantitative tail certificate
above is the actual research target.

## 5. Relation to the earlier centered Fourier and AHVRPNT endpoints

For the modulus-six projection main term M_N of
GOLDBACH_ARITHMETIC_CERTIFICATE_B.md, the centered defect C_N satisfies
G(N)=M_N(1-C_N), with M_N/N -> 3 or 3/2 along the corresponding classes.
Hence under covered Universal RH,

    1-C_N = (N S(N)/M_N)(1-B_N+O(N^(-1/64))).

The minor-arc certificate gives a uniform positive centered-Fourier
margin on a tail because S(N)>=2 C_2 and M_N/N is bounded above.
If all the finitely many remaining even integers >=8 are Goldbach,
take the minimum of their positive margins and the tail margin to
recover GOLDBACH_CENTERED_FOURIER_CERTIFICATE.

The earlier AHVRPNT finite spectral readout can encode the same prime
exponential sums. It does not by itself establish the minor-arc bound:
the number of tests and their dependence on N must be controlled, and
the required bound concerns signed correlations rather than absolute
energy. No circular assumption of the target or new spectral RH object
is introduced.

## 6. Evidence boundary

Derived: covered Universal RH -> conductor-uniform character prime estimate
(classical theorem) -> positive major-arc term with power-saving error;
covered Universal RH -> exceptional-set estimate (classical theorem);
minor-arc certificate -> eventual strong Goldbach -> all-range strong
Goldbach with matching finite base.

Open: literal family coverage if not already supplied by the selected U;
the uniform signed minor-arc certificate; effective overlap for full
all-range closure. This is a classical circle-method derivation
specialized to the project, not a claimed original proof of Goldbach.
No Lean compilation, kernel audit, new axiom, provider-pin change,
or proof-evidence promotion was performed.
