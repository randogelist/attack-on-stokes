# Reverse implication from twin primes to RH

**Lean source · Reverse direction · 20 December 2026**

The root is `AttackOnTPC.RHTPC.ReverseProof.main` in the `attack-on-tpc` package. It builds on the existing Mellin coefficient and deficit tests. The native E‑03 build of [the checked source](https://github.com/randogelist/attack-on-stokes/tree/95a1d5606f7c834b8287576cf4d44219ecf31bbd/attack-on-tpc/AttackOnTPC/RHTPC/ReverseProof) finished with exit code 0. All 15 axiom reports in the root list only `propext`, `Classical.choice` and `Quot.sound`. This is a native work check. Final certification is separate.

## Main statements

| Theorem | Inputs | Conclusion |
| --- | --- | --- |
| `analytic_tpc_iff_Q` | None | Divergence of the parity mass is equivalent to cofinal shifted-LCM equalities |
| `tpc_iff_cofinalQ` | None | Ordinary TPC is equivalent to those equalities |
| `holomorphicMellinRemainder` | None | The differentiated rank series has a holomorphic remainder |
| `reverse_mellinRates` | None | The pair of rate bounds required under failure of RH |
| `reverse_mellinGrowth` | None | Original logarithmic energy growth test if RH fails |
| `reverse_deficitTest` | None | Eventual violation of the deficit cap if RH fails |
| `reverse_deficit_power` | Failure of RH | Eventual lower power bound on the integer deficit |
| `rh_of_cofinal_deficit` | Cofinal deficit bound at exponent $5/2+\varepsilon$ for each $\varepsilon>0$ | RH |
| `rh_of_survivor_cutoffs` | Cofinal survivor cutoffs satisfying the mixed inequality there | RH |
| `rh_of_ordinary_tpc` | Mixed sieve CX and TPC | RH |
| `rh_of_Q_equalities` | Mixed sieve CX and cofinal equalities | RH |
| `rh_of_analytic_tpc` | Mixed sieve CX and divergent parity mass | RH |
| `rh_of_gp_tail_floor` | Mixed sieve CX and the GP tail floor | RH |
| `rh_of_joint_cutoffs` | Cofinal twin starts satisfying the sieve inequality there | RH |
| `rh_of_fourth_bound` | Cofinal fourth-power bound | RH |

The mixed sieve inequality remains conjectural. The [definitions](../Spine/Definitions.lean) specify the quantities and the exact eventual inequality. This source does not establish TPC, an unconditional implication from TPC to RH, or the converse. The earlier `rh_from_*` statements retain the analytic argument explicitly for reuse.

## Arithmetic and analytic versions of TPC

The natural-number quotient is stored as a numerator and a positive denominator. For the shifted LCM, an integer enters exactly when it is positive and either it or its translate by two is nonprime. At an odd index the denominators are equal. Equality of the numerator products forces every positive monotone factor to remain unchanged.

In `OddQuotient.lean`, the divisor tests at primes and at prime squares show that an equal index $2m+1$ is squarefree and that every prime factor starts a twin pair. If all of them were at most $N$, the index would divide $N!$. Consequently

$$
Q(2m)=Q(2m+1),\qquad N!<2m+1
\quad\Longrightarrow\quad
\exists p>N,\quad p\mid 2m+1,\quad p,p+2\text{ prime}.
$$

The direct route avoids the full shifted-LCM quotient formula. The converse uses the two changed floors at a prime index.

In `ParityKernel.lean` the sampled parity mass is

$$
\sum_{\substack{p\le 2X\\p,p+2\ \mathrm{prime}}}
\log p\sum_{X\le n<2X}
\mathbf 1_{\lfloor n/p\rfloor\ \mathrm{odd}}\log((n+1)/n).
$$

For fixed $p$ and $X\ge 2p$ the inner sum lies between $1/8$ and $1$. Pairing cells at distance $p$ gives the lower bound. One arbitrarily large twin start therefore suffices for each requested threshold on all later samples.

The optional theorem `rh_from_log_ratio` takes the exact finite identity `LogParityIdentity factorialLogF shiftedLogQ`. For the single logarithmic average at $Y=2X$, `rh_from_average` additionally takes `StirlingBaseline factorialLogF`. Neither extra input occurs in `rh_from_analytic_tpc` or `rh_from_Q`.

## Holomorphic remainder

Write

$$
M(s)=\sum_{n\ge2}U_n n^{-s-2},\qquad J(s)=s(s+1)M(s),\qquad L(s)=(s-1)\zeta(s)
$$

with the regular value for $L$ at one. The construction uses a holomorphic $E$ on $\Re s>1/2$ whose derivative identity on the original germs reads

$$
J'(s)=E(s)-L'(s)/L(s).
$$

Two Abel summations in `RankBridge.lean` give $J=L_{\rm main}-A$ in the half-plane of absolute convergence. The coefficient of $L_{\rm main}$ is $1/\log n-\mathbf1_{n\text{ prime}}$ for $n\ge2$ and zero at one. With $b_n=\Delta U_n-\epsilon_n$ and bounded rounding error $\epsilon_n$, set

$$
P_n(s)=n^{-s}-(n+1)^{-s}-s n^{-s-1},\qquad
A(s)=\sum_{n\ge1} b_nP_n(s)+s\left(\sum_{n\ge1}U_nP_n(s+1)-\sum_{n\ge1}\epsilon_n n^{-s-1}\right).
$$

The unit-interval Taylor bound $|P_n(s)|\le |s||s+1|n^{-\Re s-2}$ gives normal convergence for $\Re s>0$ using $b_n=O(n)$ and $U_n=O(n^2)$. Differentiation gives

$$
E(s)=1-\left(\zeta(s)-\frac1{s-1}\right)
 -\sum_{p\ \mathrm{prime}}\sum_{j\ge2}\frac{\log p}{p^{js}}-A'(s).
$$

The regularized zeta term uses its value at one. The bound on $\psi-\theta$ gives the half-plane $\Re s>1/2$ for the higher prime powers. The Taylor coefficient calculation uses the iterated derivative of the absolutely convergent rank series. Local factorization of $(s-1)\zeta(s)$ then supplies the simple poles and their nonzero residues.

### Why this does not already prove RH

**Additional observation on paper.** Holomorphic continuation of $J'$ itself from $\Re s>1$ to $\Re s>1/2$ is equivalent to RH. Under RH, $L$ has no zeros there, and $E-L'/L$ gives the continuation. Conversely, if $F$ continues $J'$, the identity theorem on the connected half-plane gives

$$
L'=(E-F)L.
$$

At any zero of $L$ of order $m\ge1$ the left side vanishes to order $m-1$, while the right side vanishes to order at least $m$. This contradiction excludes every such zero, including multiple zeros. Reflection gives RH. This extra equivalence is a paper consequence, separate from the Lean work check.

## From the disk expansions to the deficit

Subtracting the finitely many principal parts gives a regular Taylor series on a larger disk. A finite difference filter removes each competing exponential while preserving the distinguished constant. Thus every sufficiently late coefficient window contains a large shifted coefficient. The real-center bound follows by inverting the two linear factors of $s(s+1)$ through contracting recurrences. The resulting rates feed the existing deficit test.

## How much arithmetic is used

Let $U_n=\sum_{j=2}^n(\lfloor C(j)\rfloor-\pi(j))$ and $W(X)=\sum_{n=2}^X\max(0,-U_n)$. If RH fails there exists $\delta>0$ such that $W(X)\ge X^{5/2+\delta}$ for **every** large integer $X$. Taking $\varepsilon=\delta/2$ proves that the following statement alone suffices for RH.

$$
\forall\varepsilon>0,\quad\forall N,\quad\exists X\ge N,\qquad W(X)\le X^{5/2+\varepsilon}.
$$

The same lower bound under failure of RH gives the original logarithmic energy estimate. The summed error between the rounded and logarithmic deficits is at most $KX^2$. Absorbing this loss gives a logarithmic deficit at least $X^{5/2+\delta/2}$. Cauchy–Schwarz yields $\mathrm{logEnergy}(X)\ge X^{4+\delta}$ for all sufficiently large $X$.

The cofinal deficit test only uses the prime counts and the harmonic predictor. Its upper bound remains open. For the sieve route, any cutoff at which $B(X)\le S(X)$ and the mixed inequality holds yields $W(X)^2\le 2X^5(1+2H_{(X+2)^2}^3)$ for $X\ge3$. The single last term of the sieve sum gives this comparison whenever $X$ is prime and no prime $q$ with $q^3\le X+2$ divides $X+2$. Twin starts qualify. The condition also allows, for example, $X=23$ with $X+2=25$. Cofinality with the mixed inequality is still a hypothesis.

The exact fourth-power hypothesis is $\forall\varepsilon>0,\ \forall N,\ \exists X\ge N,\ B(X)\le X^{4+\varepsilon}$. No primality restriction is imposed in that version. It is an alternative sufficient input and is not proved here.

## A weaker sufficient comparison on paper

Even the last summand can be replaced by a lower bound for the whole sum. Suppose for every $\varepsilon>0$ there are arbitrarily large common cutoffs satisfying

$$
\left(\tfrac12+X^{-\varepsilon}\right)B(X)\le S(X),
\qquad S(X)+X^3R(X)\le X^{4+\varepsilon}+\tfrac12 B(X).
$$

No primality of the cutoff is required. The two inequalities together give

$$
X^{-\varepsilon}B(X)\le X^{4+\varepsilon}+X^3|R(X)|
  \le X^{4+\varepsilon}+2X^4 H_{(X+2)^2}^{\,3}.
$$

For each $\eta>0$, set $\varepsilon=\eta/3$. For large common cutoffs the harmonic factor $2H_{(X+2)^2}^{\,3}$ is at most $X^\varepsilon$, and $X^\varepsilon\ge2$. Hence $B(X)\le 2X^{4+2\varepsilon}\le X^{4+\eta}$. This is precisely the cofinal fourth-power hypothesis of `rh_of_fourth_bound`, so RH follows. The original CX together with TPC supplies the common cutoffs since $S(X)\ge B(X)$ at twin starts and $X^{-\varepsilon}\le1/2$ eventually. This weakening is a sufficient condition derived on paper. Its existence has not been proved.
