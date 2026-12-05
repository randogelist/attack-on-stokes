# UNIVERSAL_RH_GOLDBACH_RAMANUJAN_SCALE — B-Tier

This refines the earlier fixed-width major-arc derivation in
[UNIVERSAL_RH_GOLDBACH_MAJOR_ARC_CLOSURE_B.md](UNIVERSAL_RH_GOLDBACH_MAJOR_ARC_CLOSURE_B.md).
The exponent 1/4 is obtained by minimizing the derived error budget, not by
choosing a conservative cutoff. The analogy with the project's Ramanujan
exponent is numerical; no implication from the automorphic Ramanujan
conjecture is asserted.

## 1. Hypotheses and notation

Assume UNIVERSAL_RH_PLUS(U) and zero-preserving coverage of all primitive
Dirichlet L-functions, including conductor one, in U. By restriction this
gives ordinary Dirichlet GRH. The family coverage is explicit because the
existing abstract UniversalCompletedLFamily need not contain all actual
Dirichlet objects automatically.

Use the classical uniform Dirichlet explicit-formula estimate, under GRH:

    theta(x,chi) = 1_{chi principal} x
                   + O(sqrt(x) log^2(qx)), x>=2,

for all Dirichlet characters mod q. The estimate follows from the uniform
von Mangoldt estimate by removing proper powers and imprimitive local
factors. See Davenport, Multiplicative Number Theory, chapters 19--20;
Ernvall-Hytönen and Palojärvi, Math. Comp. 91 (2022), 1317--1365,
https://doi.org/10.1090/mcom/3691 . A statement of the uniform estimate:
https://kokunoyumeto.github.io/open-math-courses-public/courses/NT-DIRL/NT-DIRL-08.html .

For even N>=4 write e(t)=exp(2*pi*i*t),

    S_N(alpha) = sum_{p<N prime} log(p) e(alpha p),
    G(N) = integral_T S_N(alpha)^2 e(-N alpha) d alpha,
    V(beta) = integral_0^N e(beta t) dt.

G(N) is the actual ordered weighted prime-pair count. Take an integer
1<=Q with 2Q^2<N, and the denominator-adapted major arcs

    M(q,a) = { alpha in R/Z : |alpha-a/q|_T <= Q/(qN) },
        q<=Q, (a,q)=1.

They are disjoint up to measure-zero boundaries: two distinct centers
have distance >=1/(q q'), while their radii sum to
Q(q+q')/(N q q') <=2Q^2/(N q q'). Set M equal to their union, m its
complement. Put A_N(Q)=Re integral_M S_N(alpha)^2 e(-N alpha) d alpha,
I_N(Q)=Re integral_m S_N(alpha)^2 e(-N alpha) d alpha, so G=A+I exactly.
Throughout put L=log(2N).

## 2. Pointwise major-arc approximation

By character orthogonality on the unit group and partial summation,

    S_N(a/q+beta) = h_q V(beta) + E_{q,a}(beta),
    h_q = mu(q)/phi(q),
    |E_{q,a}(beta)| << sqrt(qN) L^2 (1+N|beta|).

Indeed the additive character expansion coefficients have squared l2 norm
1, hence l1 norm <=sqrt(phi(q)). The principal coefficient is h_q.
The primes dividing q contribute at most log q. Apply the uniform
character estimate to the phased prime sum by Stieltjes partial summation;
the endpoint at N is not prime because N>=4 is even. This proves the
bound for all q<=Q including q=1.

## 3. Signed cross-term improvement

Do not sum the pointwise absolute errors across a. For each d|q put

    P_d(N,beta) = sum_{p<N prime, p=N mod d} log(p) e(beta p),
    b_d(N) = 1_{gcd(N,d)=1}/phi(d).

From the same uniform GRH estimate by orthogonality and partial summation,

    P_d(N,beta) = b_d(N) V(beta)
                   + O(sqrt(N) L^2 (1+N|beta|)).

If gcd(N,d)>1, any prime in the progression must equal its common prime
divisor, if one exists, so the bound holds with main term zero.

The Ramanujan sum c_q(k)=sum_{a mod q unit} e(ak/q) satisfies
c_q(k)=sum_{d|gcd(q,k)} d mu(q/d). Consequently

    sum_{a mod q unit} e(-aN/q) S_N(a/q+beta)
      = sum_{d|q} d mu(q/d) P_d(N,beta).

The coefficient of V on the right is exactly h_q c_q(N). To see this,
average c_q(u-N) over the units u mod q. Reduction from units mod q onto
units mod d is surjective with constant fiber cardinality phi(q)/phi(d).
The divisor expansion of the average is therefore
sum_{d|q} d mu(q/d) b_d(N). On the other hand, expanding c_q(u-N) first
and summing over u gives mu(q)c_q(N)/phi(q), since a is a unit.

Subtract the main terms to get the signed estimate

    |sum_{a mod q unit} e(-aN/q) E_{q,a}(beta)|
        << sigma_1(q) sqrt(N) L^2 (1+N|beta|).

In the expansion of S_N^2 on M, the integrated cross term is therefore
bounded in absolute value by

    C sqrt(N) L^2 sum_{q<=Q} sigma_1(q)/phi(q)
            * integral_{|beta|<=Q/(qN)} |V(beta)|(1+N|beta|) d beta.

As |V(beta)| <= min(N,1/(pi|beta|)), the integral is O(Q/q): substitute
u=N|beta| and use min(1,1/u)(1+u)<=2 for u>0.
For every eta>0, sigma_1(q)/phi(q) <<_eta q^eta, by the elementary
bounds tau(q)<<_eta q^eta and phi(q)>>_eta q^(1-eta), with adjusted
epsilon allocations. Summation gives

    cross error <<_epsilon N^epsilon sqrt(N) Q.

## 4. Quadratic residual

Use the pointwise major-arc estimate on the quadratic error term alone.
Its total absolute integral is

    << L^4 sum_{q<=Q} phi(q) qN
                     * Q/(qN) * (1+Q/q)^2
    << L^4 Q^3 sum_{q<=Q} phi(q)/q^2
    << Q^3 L^5.

Here Q/q>=1 and phi(q)<=q. This is <<_epsilon N^epsilon Q^3.

## 5. Uniform main term and truncation

For each denominator define J_q=integral_{|beta|<=Q/(qN)}
V(beta)^2 e(-N beta) d beta. Fourier inversion of the convolution of two
interval indicators gives the full integral N, while |V(beta)|^2
bounds its omitted tail by O(Nq/Q). Thus J_q=N+O(Nq/Q).

The integrated main term is sum_{q<=Q} mu(q)^2 c_q(N) J_q / phi(q)^2.
For completeness, its uniform truncation estimates follow as follows.
Write c_q for the real Ramanujan sum, |c_q(N)|<=gcd(q,N) for squarefree
q, and for every small eta>0 use phi(q)>>_eta q^(1-eta). Then

    sum_{q<=Q} q mu(q)^2 |c_q(N)|/phi(q)^2
      <<_eta Q^(2 eta) sum_{q<=Q} gcd(q,N)/q
      <<_eta Q^(2 eta) tau(N) (1+log Q).

The last step follows by gcd(q,N)<=sum_{d|q,d|N}d and q=d*m.
For the singular-series tail, take eta<1/3 and use

    sum_{q>Q} mu(q)^2 |c_q(N)|/phi(q)^2
      <<_eta Q^(-1+3 eta) sum_{q>=1} gcd(q,N)/q^(1+eta)
      <<_eta Q^(-1+3 eta) zeta(1+eta) tau(N).

As Q<=sqrt(N), choosing eta and the divisor-bound exponent sufficiently
small in terms of epsilon makes both truncation contributions together
O_epsilon(N^(1+epsilon)/Q).

The absolutely convergent Euler product (for each fixed even N) is

    S(N) = sum_{q>=1} mu(q)^2 c_q(N)/phi(q)^2
         = 2 C_2 product_{p|N,p>2} (p-1)/(p-2),
    C_2 = product_{p>2}(1-1/(p-1)^2)>0.

The local factor is 1+1/(p-1) when p|N and 1-1/(p-1)^2 otherwise.
In particular S(N)>=2 C_2 uniformly.

## 6. Extremal theorem

Combining all three bounds, for every epsilon>0 uniformly over even
N and integer 1<=Q with 2Q^2<N,

    A_N(Q) = N S(N) +
      O_epsilon(N^epsilon (N/Q + sqrt(N) Q + Q^3)).

For Q=floor(N^theta), 0<theta<1/2, the exponent in this bound is
max(1-theta, 1/2+theta, 3 theta)+epsilon.
Its unique minimum occurs at theta=1/4, where all three terms have
exponent 3/4. The cutoff is thus Q=floor(N^(1/4)), and

    A_N(Q) = N S(N) + O_epsilon(N^(3/4+epsilon)),
    A_N(Q)/(N S(N)) = 1 + O_epsilon(N^(-1/4+epsilon)).

If a strict subcritical cutoff Q=floor(N^(1/4-delta)) is preferred,
0<delta<1/4, its loss is precisely O_epsilon(N^(3/4+delta+epsilon)).
Taking delta down to zero recovers the optimal exponent of this
three-term estimate. There is no claim of an absolute lower bound on
the actual error or optimality across other analytic methods.

## 7. Weaker final arithmetic certificate

For the fixed optimized major arcs, the exact total count gives

    G(N) = N S(N) + I_N(Q) + O_epsilon(N^(3/4+epsilon)).

It suffices to show the following one-sided minor-arc margin, even
without a uniform fractional margin:

    GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN (OPEN):
    exists eta>0, c>0, N0 such that for every even N>=N0,
       I_N(Q) + N S(N) >= c N^(3/4+eta).

Take epsilon<eta. The proved major-arc error is then dominated by the
margin, yielding G(N)>0 eventually. Equivalently in terms of the earlier
defect B_N=-I_N(Q)/(N S(N)), the required margin is
1-B_N >= c N^(-1/4+eta)/S(N).
For 0<eta<1/4 this allows a vanishing fractional margin; a constant
positive fractional margin implies it. A stronger possible endpoint
I_N(Q)=O_epsilon(N^(3/4+epsilon)) would yield the full binary asymptotic
with quarter-scale relative error, but is not needed for positivity.

At the exact boundary eta=0 the epsilon-loss estimate cannot by itself
establish dominance. An effective threshold and matching verified
finite base remain necessary for all-range strong Goldbach.

No new axiom, Lean execution, kernel audit, or proof-evidence promotion
was introduced. This is a B-Tier conditional mathematical derivation.
The local Goldbach investigation is unchanged in scope; the root
MMSM/GGH goal and provider pin are unchanged.
