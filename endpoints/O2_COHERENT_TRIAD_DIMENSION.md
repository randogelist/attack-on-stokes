# O2 — coherent triadic dimension and an energy-paid absorption criterion

Status: on-paper conditional theorem and static obstruction.
The native signed cap and mixed-work receivers are unchanged.
No universal O2 admission, native compiler pass or A-tier promotion
is asserted.

This develops the structural direction after
O2_SIGNED_ANNULAR_FLUX.md. Unlike a raw shell amplitude condition,
the hypothesis below counts normalized positively oriented
triadic transfers, retaining phase and polarization information.

## 1. Positive radial coherence

Fix d>=5, q=d-4>0, nu>0, and one actual mean-zero native LH
velocity slice. Write z_h=u_hat(h), A_h=|z_h|, rho_h=2*pi*|h|,
k=j+l and T(k,j)=2 Re <forceTerm(k,j),z_k>.

The established conservative and advective bounds give

    |T(k,j)| <= P(k,j)
       = 2 min(rho_k,rho_l) A_k A_j A_l.

Define the nonnegative radial coherence

    gamma(k,j) = [sgn(rho_k-rho_l) T(k,j)]_+ / P(k,j)

if P>0, and zero otherwise. The actual transfer vanishes when
P=0, so no estimate loses a zero-denominator case.

Then 0<=gamma<=1. The native involution
tau(k,j)=(k-j,-j) swaps the two tested radii and negates T.
Fourier reality preserves the modulus of z_j, so

    gamma(tau(k,j))=gamma(k,j).

For the cap m_R(h)=min(rho_h^q,R^q), R>=1, put

    C_R(k,j)=1/2 (m_R(k)-m_R(l)) T(k,j).

Monotonicity of the cap in radius implies the exact identity

    [C_R(k,j)]_+
       = (1/2)|m_R(k)-m_R(l)| gamma(k,j) P(k,j).

This also holds for equal radii and when both cap weights
are saturated: the left and right sides both vanish.

Consequently, on the invariant all-high region rho_k,rho_j,rho_l>K,
the positive part of the actual signed highCapWork satisfies

    [highCapWork]_+ <= sum_(all-high) [C_R]_+
                    <= sum_(all-high) m_R(k) gamma(k,j) P(k,j).

For the last inequality use |m_R(k)-m_R(l)|<=m_R(k)+m_R(l),
then the involution to reindex the second half of the sum.
We prove the right-hand series summable below from finite sums.
The left-hand cap-difference series is already absolutely summable
by the finite-complement argument, regardless of the new hypothesis.

This is not an absolute bound for the negative highCapWork:
negative transfer is favorable in the admission budget and is not
charged. The definition of gamma is independent of the cap radius.

## 2. Ordered row condition, including both high slots

Let lambda_n=2^n, S_n={h:lambda_n<=rho_h<2 lambda_n}.
Take K=lambda_N with fixed N>=0. Only nonzero all-high triads
are considered. Sort the three NAMED slots (k,j,l) into
smallest, middle, largest shell indices n<=r<=m.
Ties may be included in more than one of the six permutations.

Incompressibility is already contained in T; the triangle
inequality forces r>=m-1. Fix a choice of named-slot permutation
and a triple (n,r,m). Within this block fix either of the two
larger actual lattice frequencies h. For each smallest
frequency p in S_n the remaining slot is uniquely determined
by k=j+l. Sum only over p for which all three slots belong to
the designated shells and lie in the all-high region.

The row bound is

    sum_p gamma(k(p),j(p))^2 <= Gamma^2 lambda_n^2,      (ROW)

for a nonnegative finite Gamma, uniformly for every eligible
permutation, block, choice of fixed high slot and fixed h.
One can equivalently define Gamma_N(u) in extended nonnegative
reals as the supremum of the square roots of these finite row
sums divided by lambda_n. Empty rows contribute zero.

The need to fix EITHER large slot is important: the subsequent
quadratic majorant pays both high-slot dissipations. A condition
for only one chosen high slot is not sufficient for this proof.

Call this a coherent dimension-two upper bound. This refers
only to growth of weighted interaction counts, not geometric
dimension of the velocity, Fourier support or physical domain.
It does not assert that the field is two-dimensional.

## 3. Energy-paid high-transfer bound

At a good physical gradient time, define

    d_R(h)=m_R(h) rho_h^2 A_h^2,
    D_i=sum_(h in S_i) d_R(h),  D_R=sum_i D_i,
    U_i=(sum_(h in S_i) A_h^2)^(1/2).

The cap gradient sum is genuinely finite by Parseval. The
ordinary kinetic Parseval identity gives sum U_i²=||u||_2².

For an ordered block (n,r,m), let a be the smallest-slot
amplitude and x,y the two larger amplitudes. Both larger radii
are at least lambda_m/2, and the output radius is below
2 lambda_m. The cap comparison and 2xy<=x²+y² give

    m_R(k) gamma P(k,j)
      <= 4 lambda_m m_R(k) gamma a x y
      <= (8*4^q/lambda_m) gamma a (d_R(h_1)+d_R(h_2)).

This is the existing high-pair estimate with a coherence factor.
No critical Sobolev sum is needed.

Now sum over any finite set of triads in that block. For the
term containing d_R(h_1), fix h_1 and vary the small slot p.
Cauchy-Schwarz and (ROW) give

    sum_p gamma(k(p),j(p)) A_p <= Gamma lambda_n U_n.

The same applies after fixing h_2. Summing over the two high
slots separately, rather than charging the whole D_R for
each small frequency, proves the block bound

    sum_(block) m_R(k) gamma P(k,j)
      <= 8*4^q Gamma (lambda_n/lambda_m) U_n (D_r+D_m).

All summands are nonnegative, so extending a finite subset
to the complete eligible rows only increases the bound.

Since U_n<=||u||_2 and sum_(n<=m) lambda_n/lambda_m<=2,

    sum_(n<=r) (lambda_n/lambda_m) U_n <= 2||u||_2.

Summing r=m,m-1 and then m costs at most 4 D_R for
the D_r+D_m factors. The at most six slot permutations cost
a factor six. Therefore every finite set of all-high triads
has its nonnegative weighted sum bounded by

    C_q Gamma ||u||_2 D_R,    C_q=384*4^q.

The finite-sum criterion yields the actual convergent series,
and section 1 gives the central estimate

    [highCapWork(d,q,R,lambda_N,u)]_+
          <= C_q Gamma_N(u) ||u||_2 D_R.             (1)

The assertion is used when Gamma_N is finite. It is not a
claim that an undefined product infinity*0 is a real number.
Every constant is independent of R.

A variant replaces the row RHS by Gamma² lambda_n^(2 alpha)
for any alpha>=1. The same proof pays the coefficient
Gamma sup_n lambda_n^(alpha-1) U_n instead of Gamma||u||_2.
For alpha=2 this is controlled by the gradient norm. But
mere L²-time integrability of the gradient does not absorb
its product with D_R, so no unconditional dimension-four
effective-count argument follows from ordinary dissipation.

## 4. Conditional O2 receiver and a necessary concentration alternative

For a fixed N, define UniformCoherentRowDepletion(d,nu,N)
as the following condition.

For every admissible datum a there is Gamma_a<infinity,
Gamma_a>=0, such that for every S0>0 there exists a common
finite H>=S0+1, and every native path with datum a has a unit
window [S,S+1] inside [S0,H] on which, for almost every t,

    Gamma_N(u(t)) <= Gamma_a.

All rows are indexed by countably many finite lattice data.
Their finite sums are measurable along the actual path (modal
coefficients are continuous, with the normalization defined
piecewise at zero). Thus this is a well-defined common a.e.
row condition, not separate uncoordinated exceptional sets.

Use the actual all-trace kinetic exponential bound to take
S0 large enough that

    C_q Gamma_a ||a||_2 exp(-nu S0) <= nu/2.

Then for each fixed R>=1, (1) gives highCapWork<=nu D_R/2
a.e. on the selected window.

For integrability of the SIGNED high work, do not use its
one-sided bound alone. The fixed-band mixed estimate gives
absolute integrability of mixedCapWork on this late window.
The actual capW is a finite complement of integrable modal
works, and native_cap_split identifies highCapWork=capW-mixed.
Hence the signed high work is genuinely integrable. Multiply
the one-sided bound by w>=0 and integrate:

    highV <= (nu/2) capV.

Since the actual kineticDefect>=0, this implies the existing
CappedHighDepletion premise with eta=1/2 and every epsilon>0,
for all R, rather than merely cofinal caps. The same receiver
proves exact periodic HilbertAdmission for every D>0.
No new regularity assumption on the initial trace is inserted.

A useful LOCAL contrapositive is available. Fix a datum,
a sufficiently late unit window, and let kappa>0 be a uniform
kinetic squared norm bound on it. Choose lateness so mixed
work is bounded in absolute value by nu D_R/4 uniformly in R.
If

    ess sup_(t in I) Gamma_N(u(t)) <= nu/(4 C_q sqrt(kappa)),

then the integrated high work is bounded above by nu capV/4.
The cap budget gives

    (nu/2) capV <= weightError(q,nu,1) kappa

at every R>=1 (discard the nonnegative kinetic defect).
The extended nonnegative cap limit consequently gives

    int_I w ||u||_(dot H^((d-2)/2))²
         <= 2 weightError(q,nu,1) kappa/nu.

The terminal half-window is then controlled with its usual
factor 2^(q+1). If that weighted critical integral is infinite,
the coherent row supremum must exceed the displayed threshold
on a set of positive time measure. For kappa=||a||_2²
exp(-2nu S) and nonzero datum, the threshold grows like
exp(nu S). This is a necessary concentration alternative for
a window with divergent weighted critical integral, NOT a
claim that any such window or actual singular solution exists.

## 5. Spatial separation from the previous criteria

The new row condition is not a disguised critical Hilbert
norm. A shear of the form u(x)=f(x_2,...,x_d)e_1 has
T identically zero, since every nonzero advecting frequency
has first coordinate zero and all amplitudes are along e_1.
Thus Gamma_N=0, regardless of critical norm finiteness.
In d>=5 choose f supported on opposite frequency pairs in
one direction with amplitudes B lambda_n^(-(d-2)/2).
The resulting real mean-zero solenoidal field is H¹, while
the critical Hilbert sum diverges.

For d>=6 a shear can even have an infinite old shell
Fourier-l1 amplitude supremum B_N. Populate on the
(d-1)-dimensional hyperplane k_1=0 a number comparable to
lambda_n^(d-1) of modes in each high dyadic shell, with
opposite-frequency reality and common amplitude
n lambda_n^(-(d-2)). Then the shell Fourier-l1 amplitude
divided by lambda_n is comparable to n, whereas its H¹
energy is of order n² lambda_n^(5-d), which is summable.
Gamma_N remains zero. This demonstrates that the coherence
condition can succeed even when the previous amplitude
hypothesis fails spatially. These are spatial examples;
the exact shear heat evolution itself is regular at
positive times.

## 6. The row condition does not follow from energy or transversality

Construct a finite family of actual real solenoidal Fourier
coefficients as follows (a static spatial field, not a path).
Take a large dyadic scale L=lambda_n. Use the angular
vectors kappa_h=2*pi*h. Fix k along e_1 with angular
radius between 23L and 24L. Let J be the lattice box of j
with angular first and second coordinates between 0.9L
and L, and absolute other coordinates <=L/(100d).
For sufficiently large L, #J>=c_d L^d. Every j is in S_n.
Every l=k-j and the fixed k are in S_(n+4), with
rho_l<rho_k. All these positive-frequency sets and their
negatives are disjoint, with no zero mode.

Write P_h for orthogonal projection onto the real
orthogonal complement of kappa_h. For a common delta>0 put

    z_k = delta e_3,
    z_j = i delta P_j e_1 / |P_j e_1|,       j in J,
    z_(k-j) = delta P_(k-j) e_3 / |P_(k-j) e_3|,

and set the opposite coefficients by complex conjugation,
all unspecified coefficients zero. Each projection has
nonzero norm bounded below by an absolute positive constant:
j is oblique to e_1 and l is almost parallel to e_1.

The actual forceTerm on this triad is positive real in
its e_3 pairing, because -i times the imaginary advector
coefficient is positive real. In particular

    T(k,j) = 2 rho_k delta³ |P_j e_1| |P_l e_3| >0,

and the radial direction is positive because rho_k>rho_l.
The normalized gamma is bounded below by a uniform constant
c>0 for all j in J. Fixing the output k is an eligible
largest-slot row. Its degree satisfies

    sum_(j in J) gamma(k,j)^2 >= c² c_d L^d.

Consequently Gamma_N>=c' L^(d/2-1) for any fixed N<=n
(with strictly all-high masks by taking n>N).
The factor delta cancels from the normalized coherence,
so the kinetic and H¹ norms can be made arbitrarily small
without changing the large row. In particular no uniform
bound on Gamma_N in terms of small kinetic or H¹ energy
alone is possible.

One can also take a sequence of separated scales with
nonoverlapping frequency boxes and sufficiently small
amplitudes delta_n to obtain a single real solenoidal H¹
field with Gamma_N=infinity for every fixed N. The actual
triadic coefficient T(k,j) depends only on the specified
three modes, so adding disjoint boxes does not alter the
lower bound on those rows. This remains a static example,
not a counterexample to eventual depletion along NSE.

## 7. Remaining analytical scope

The coherent degree criterion is a sufficient independent
structural route to the exact O2 receiver. It incorporates
sign and polarization and exposes a precise concentration
alternative. It is not automatically satisfied by
incompressibility, Parseval, exponential energy decay, or
the earlier flux locality estimates.

The new task is to control the evolution or time-window
depletion of these coherent rows on genuine trajectories,
not merely count possible triads or assume arbitrary phases
are incoherent. The static examples rule out a direct
energy-only row-count bound. The signed annular residual
route remains available as an alternative.

No branch change, provider pin adoption, native compiler
execution, or closure signal follows from this note.
