# PAHVRPNT and subexponential growth

*19 December 2026 · Research notes on the P-functional and AHVRPNT*

[Arbitrary shifts](PAHVRPNT_Arbitrary_Shifts.md) · [Multiplicity](PAHVRPNT_Multiplicity.md) · **Subexponential growth** · [RH-type admission](PAHVRPNT_RH_Admission.md)

OZDI asks whether all derivatives of the zeta function at the odd integers $3,5,7,\ldots$, including order zero, are jointly algebraically independent over $\mathbb Q$. Section 1 reduces this question to one scalar growth estimate. A Lean version of the zero-rate equivalence is linked below. Section 3 uses the PAHVRPNT tangent to recover the exact order of a zero. The subexponential upper bound for the full odd-zeta family remains open.

## 1. One sequence for the entire question

Let $Z_{k,m}=\zeta^{(m)}(2k+3)$ for $k,m\ge0$. Fix any effective enumeration $P_1,P_2,\ldots$ of all nonzero integer polynomials of finite support in these variables. Clearing denominators covers rational relations. One possible ordering uses increasing bounds on coordinate indices, total degree and absolute coefficient height, with a fixed lexicographic order within each new group.

For each coordinate choose finite approximations $X_{i,N}$ with

$$
|X_{i,N}-Z_i|=O_i(4^{-N}).
$$

Section 2 gives an explicit formula. Define

$$
G_N=\max\left(1,\ \max_{1\le j\le N}
 \frac{1}{\max\{2^{-\lfloor N/j\rfloor},\,|P_j(X_N)|\}}\right).
$$

Only the coordinates occurring in the first $N$ polynomials are needed. The denominator stays positive even for accidental zeros at a finite cutoff.

**Theorem.** Write $J=\min\{j:P_j(Z)=0\}$, taking $J=\infty$ if there is no relation. Then

$$
\boxed{\lim_{N\to\infty}\frac{\log_2 G_N}{N}=\frac1J},
 \qquad 1/\infty=0.
$$

If $J<\infty$, then in fact $G_N=2^{\lfloor N/J\rfloor}$ for every sufficiently large $N$. Thus

$$
\boxed{\mathrm{OZDI}\iff G_N=e^{o(N)}\iff
 \liminf_{N\to\infty}G_N^{1/N}=1.}
$$

**Proof.** Each fixed polynomial has $P_j(X_N)=P_j(Z)+O_j(4^{-N})$ by local boundedness of its derivatives. Each fixed $P_j$ with $P_j(Z)\ne0$ therefore contributes a bounded quantity eventually. A relation contributes its full cap $2^{\lfloor N/j\rfloor}$ eventually. If there is a first relation, all earlier terms are eventually bounded and all later terms have smaller or equal caps. This proves eventual equality. If there is no relation, fix $K$. The first $K$ terms are eventually bounded by some $C_K$, and all remaining terms are at most $2^{N/(K+1)}$. Thus the upper exponential rate is at most $1/(K+1)$ for every $K$. The lower rate is nonnegative.

The cap is essential to this proof. Pointwise nonvanishing gives no uniform lower bound over a growing set of polynomials. The positive rate depends on the ordering. Whether the rate is zero is independent of it. One observed finite rate cannot certify an infinite family.

## 2. Finite input

Take $X_{(k,m),N}=E_{2N}^{(m)}(2k+3)$, where the Euler transform of the alternating series gives

$$
E_L(s)=\frac{1}{1-2^{1-s}}\sum_{\ell=0}^{L-1}2^{-\ell-1}
       \sum_{j=0}^{\ell}(-1)^j\binom{\ell}{j}(j+1)^{-s}.
$$

In the Mellin integral the geometric tail of the kernel is bounded by $2^{-L}e^{-u}$. Indeed the $\ell$-th summand contributes $2^{-\ell-1}e^{-u}(1-e^{-u})^\ell$ and the infinite sum equals $e^{-u}/(1+e^{-u})$. On the closed disk of radius $1/2$ about each selected odd integer the factors $\Gamma(s)$ and $1-2^{1-s}$ in the denominator are bounded away from zero. Cauchy estimates give $E_L^{(m)}(2k+3)-Z_{k,m}=O_{k,m}(2^{-L})$.

The value-only inputs are rational. Derivative inputs may be replaced by rational enclosures evaluated to absolute error $4^{-N}$. This preserves the theorem and makes each $G_N$ a finite rational expression. No uniform running-time estimate over the enumeration is claimed.

## 3. Exact multiplicity from the same growth scale

The sequence $G_N$ uses only $X_N$. Here we add a displacement to study one fixed nonzero polynomial $P$ on a finite support $I$. Let $h=\operatorname{ord}_Z P$. Use $r_N=\lceil\log_2(N+1)\rceil$ and

$$
a_n(k,m)=\Lambda(n)(-\log n)^m n^{-2k-3},\quad
 W_N=\sum_{2\le n\le N}a_n n^{-2r_N},\qquad
 A_N=P(X_N+2^{-N}W_N).
$$

Then $A_N\ne0$ eventually and

$$
\boxed{\lim_{N\to\infty}|A_N|^{-1/N}=2^h.}
$$

Following the [multiplicity argument](PAHVRPNT_Multiplicity.md), expand $P(Z+H)=\sum_{j\ge h}T_j(H,\ldots,H)$ with symmetric forms. The full tangent is $V_r=\sum_{n\ge2}a_n n^{-2r}$. For $h>0$, the prime rows span the finite coordinate space. A nonzero covector evaluated on primes is detected by its smallest active $k$, then highest active $m$ there, after dividing by the corresponding nonzero prime factor. Thus some tuple of $h$ prime rows gives a nonzero value of $T_h$. Their product has exactly $h$ prime factors with multiplicity. In the Dirichlet series of $T_h(V_r,\ldots,V_r)$, its coefficient is a positive integer multiple of that tensor value because every factorization into $h$ nonunit factors consists precisely of those primes. The series converges absolutely. Let $q$ be its least surviving index and $c\ne0$ the corresponding coefficient. For $h=0$ take $q=1$ and $c=P(Z)$.

The full leading form is asymptotic to $c q^{-2r_N}$ by dominated convergence. After factoring $2^{-N}$ out of the displacement, the vector error is $O_I(2^{-N}+(N+1)^{-2r_N})$, since $\sum_n\|a_n\|<\infty$. This is $o(q^{-2r_N})$ for each fixed $q$. Higher Taylor terms contribute $O_P(2^{-N})$ after division by $2^{-Nh}$. Consequently

$$
A_N\sim c\,2^{-Nh}q^{-2r_N},\qquad
 -\log_2|A_N|=Nh+2r_N\log_2 q-\log_2|c|+o(1).
$$

The leading coefficient of $N$ gives multiplicity. The term of order $\log N$ identifies the first surviving Dirichlet index. For a minimal rational relation $h=1$ and the leading form is the PAHVRPNT response $M_P(2r_N)$.

## 4. Which arithmetic target?

| Polynomial family used to define $G_N$ | Meaning of subexponential growth |
|---|---|
| $aX+b$, integers $a\ne0,b$, at one fixed odd-zeta value | Irrationality of that value |
| All nonzero integer polynomials in one variable at that value | Transcendence of that value |
| Finite multivariate polynomials in the values, $m=0$ | Joint algebraic independence of odd-zeta values |
| Finite multivariate polynomials in all jets | OZDI |

For cofinally many transcendental values the exact condition is

$$
\forall K\ \exists k\ge K:\quad
 \lim_{N\to\infty}N^{-1}\log G_N(k)=0
$$

using the univariate polynomial family. Hold $k$ fixed as $N$ increases. Under a common enumeration, the rates can tend to zero as $k\to\infty$ even if every value is algebraic, since finitely many nonzero univariate polynomials have only finitely many roots and the odd-zeta values are distinct.

**Evidence.** The [Lean formulation](../secondgen/README.md#subexponential-growth-target) uses a surjective list of nonzero rational polynomials, with zero-based indexing. It proves the zero-rate equivalence for coordinate errors $o(2^{-N})$ and instantiates it using finite Dirichlet sums with noncomputable cutoffs. The [native check](https://github.com/randogelist/test/actions/runs/50416329568/job/155555259821) covers [source `edd2cd7597`](https://github.com/randogelist/attack-on-stokes/commit/edd2cd759772b452ac4e713e8d86a9c81d0cc122). The exact positive rate $1/J$, the Euler estimate in Section 2 and the multiplicity argument in Section 3 remain on paper. The [compiled diagonal criterion](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/secondgen/PreLean/Spine/Admission/PAHVRPNT.lean#L249-L267) motivates the tangent in Section 3. Deriving $G_N=e^{o(N)}$ for all odd-zeta jets would prove OZDI.

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [Taylor tests and Lean evidence](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L526)
