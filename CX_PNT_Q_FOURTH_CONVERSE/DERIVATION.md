# Fourth powers and the converse to the prime-product criterion

20 December 2026 · main · original derivation

The original draft below describes the variable-base module. The package now also includes a draft for the sharp inequality, with a discrete estimate and separate finite checks. See [README.md](README.md) for its hypotheses and verification status.

For integer $N\ge1$ put
$$
 C(N)=\prod_{p<N}p^{N-p},\qquad T(x)=\sum_{p\le x}(x-p)\log p .
$$
Here $p$ runs over rational primes. In particular $C(1)=1$ and $T(N)=\log C(N)$.

**Main result on paper.** With ordinary RH in its usual meaning, the following are equivalent.

1. The Riemann hypothesis holds.
2. The project's `CX_PNT_Q_FOURTH` holds. For every $1/2<a<1$ there is $B_a\ge0$ such that, eventually in the positive integers $m$,
   $$
   \frac{\log C(m^4)}{m^4}\ge\frac{m^4}{2}-B_a(m^4)^a.
   $$
3. There is one $K\ge0$ such that $T(N)\ge N^2/2-KN^{3/2}$ at every positive integer $N$.
4. There is one $K\ge0$ such that $T(m^4)\ge m^8/2-Km^6$ for every $m\ge1$.
5. The following integer inequality holds at every integer $m\ge6$.
   $$
   \boxed{(m^2+4)^{m^{10}} < m^{2m^{10}} C(m^4)^8.}
   \tag{A}
   $$

**The starting integer 6 is sharp.** At $m=5$ the reverse strict inequality holds. The finite check and the proof for all large cutoffs are given below. The implication from RH to the bound is conditional throughout. This gives no independent proof of RH.

**Evidence.** [E-02 checked 2 ⇒ 1](https://github.com/randogelist/test/actions/runs/50598367483/job/156127543297) at [the forward source](https://github.com/randogelist/attack-on-stokes/commit/3f3b117a555681b8e9b44b233d70973b107388d0) with the estimate as an explicit argument. The new Lean package prepares 1 ⇒ 3 ⇒ 4 ⇒ 2 and the integer version (D) below. All new Lean sources await native verification. The explicit constants, the test (A) and the finite check are separate paper and computational results.

## 1. Removing the higher prime powers

Let $\Lambda$ denote the von Mangoldt function, $\psi(x)=\sum_{j\le x}\Lambda(j)$, $\vartheta(x)=\sum_{p\le x}\log p$, and
$$
 P(x)=\sum_{j\le x}(x-j)\Lambda(j).
$$
A term at $j$ occurs in the prefixes at $j,j+1,\ldots,N-1$. Consequently, for integer $N\ge1$,
$$
\begin{aligned}
 P(N)&=\sum_{k=0}^{N-1}\psi(k)=\log\prod_{k=1}^{N-1}\operatorname{lcm}(1,\ldots,k),\\
 T(N)&=\sum_{k=0}^{N-1}\vartheta(k).
\end{aligned}
$$
The first equality with the lcm uses that the logarithm counts $\log p$ once per prime power $p^r\le k$. The [Mathlib Chebyshev bound](https://github.com/randogelist/attack-on-stokes/blob/4c91cfd9d429cb8f27652603a74cd608509c8fa2/LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/Chebyshev.lean) gives an absolute $A\ge0$ with $0\le\psi(k)-\vartheta(k)\le A\sqrt{k}$. Therefore
$$
 0\le P(N)-T(N)\le A N\sqrt N . \tag{B}
$$
This is an unconditional arithmetic equivalence between the two one-sided lower bounds at this scale. In particular the [existing prime-square input](https://github.com/randogelist/attack-on-stokes/blob/4c91cfd9d429cb8f27652603a74cd608509c8fa2/rh-red/RHRed/PrimeBase.lean)
$$
 P(n^2)\ge n^4/2-Kn^3\qquad(n\ge1)
$$
gives assertion 4 by taking $n=m^2$ and using (B), with constant $K+A$. This direct arithmetic implication requires no zero-location assumption.

## 2. How the reverse proof uses RH

The new draft uses the following existing conductor-one results, with $X\ge4$. Each nontrivial zero $\rho$ is counted with analytic multiplicity $d_\rho$.

* The [truncated explicit formula bound](https://github.com/randogelist/attack-on-stokes/blob/4c91cfd9d429cb8f27652603a74cd608509c8fa2/rh-red/RHRed/Explicit.lean) supplies a common height $2\le H\le X$ with $H^2\le X^{3/2}$ and a constant $C_0$ independent of $X$. Uniformly for $H\le u\le X$ it gives
  $$
  u-\psi(u)\le C_0\sqrt X+
    \sum_{|\Im\rho|<H}\Re\!\left(d_\rho\,u^\rho/\rho\right).
  $$
* The [integrated wave estimate](https://github.com/randogelist/attack-on-stokes/blob/4c91cfd9d429cb8f27652603a74cd608509c8fa2/rh-red/RHRed/Wave.lean) needs $X^{\Re\rho}\le2\sqrt X$. Ordinary RH gives $X^{\Re\rho}=\sqrt X$ for these zeta zeros, since the modulus-one $L$-function is $\zeta$. Integrating the finite sum gains a factor $1/(\rho+1)$.
* The [mass estimate](https://github.com/randogelist/attack-on-stokes/blob/4c91cfd9d429cb8f27652603a74cd608509c8fa2/rh-red/RHRed/Mass.lean) supplies $M$ independent of the height with $\sum_{|\Im\rho|<H}d_\rho/(|\rho||\rho+1|)\le M$.

Since $\psi\ge0$, the cost below $H$ is at most $H^2/2$. Integrating the bound above $H$ and applying the [finite sum identity](https://github.com/randogelist/attack-on-stokes/blob/4c91cfd9d429cb8f27652603a74cd608509c8fa2/rh-red/RHRed/DirectSum.lean) gives
$$
 X^2/2-P(X)\le (1+C_0+4M)X^{3/2}.
$$
Increasing the constant by 2 covers $N=1,2,3$ since $P(N)\ge0$. This and (B) give 3. Taking $N=m^4$ gives 4. Dividing by $m^4$ and using $m^2\le (m^4)^a$ for $m\ge1$ and $a>1/2$ gives 2 with one common constant.

The draft adapts the integration in [RHRed.Provider](https://github.com/randogelist/attack-on-stokes/blob/4c91cfd9d429cb8f27652603a74cd608509c8fa2/rh-red/RHRed/Provider.lean). It supplies the zero estimate from the variable `hrh : RiemannHypothesis` and does not apply the closed `RHRed.primeSquareLower` or `RHRed.projectedRH`. Its arithmetic half also accepts `RHRed.PrimeSquareLower` as a separate premise.

## 3. Getting a usable constant under RH

To prove (A) we need numerical control beyond the unspecified constant in section 2. Use the integrated zeta explicit formula from [the prime-product derivation](https://chatgpt.com/library?file_id=libfile_3696fae38eb88191867139028d9cbaae&account_id=personal). For $x>1$ and $c=\log(2\pi)$ it reads
$$
 P(x)=\frac{x^2}{2}-cx-\sum_\rho\frac{x^{1+\rho}}{\rho(1+\rho)}
  +\frac{\zeta'(-1)}{\zeta(-1)}-\sum_{j\ge1}\frac{x^{1-2j}}{2j(2j-1)} .
$$
The sums include multiplicities. This is Mellin inversion for $-\zeta'/\zeta$ with multiplier $x^{s+1}/(s(s+1))$. Shifting left accounts for the pole at 1, the zeta zeros, and the poles of the multiplier at 0 and $-1$. Horizontal sides may be taken along heights avoiding zeros, where the logarithmic derivative is $O(\log^2 |s|)$ in each fixed strip. On successive negative odd vertical lines the functional equation bounds the logarithmic derivative by $O(\log(2+|s|))$, and the remaining integral tends to zero. The integrated kernel vanishes at the endpoint, so prime powers require no half-weight correction.

Under RH the logarithmic derivative of the completed xi product at 1 yields
$$
 \sum_\rho\frac{1}{|\rho(1+\rho)|}
 \le\sum_\rho\frac{1}{|\rho|^2}
 =2+\gamma-\log(4\pi)<0.05 .
$$
The constant term $c-1+\gamma-\zeta'(2)/\zeta(2)$ is between 0 and 4, and the final series is at most $\log 2$. Thus
$$
 P(x)=x^2/2-cx+F(x),\qquad |F(x)|\le 0.05x^{3/2}+4
$$
for $x\ge1$ by continuity, and for $0\le x<1$ by $P(x)=0$.

All even exponents can be removed at once. With $y=\sqrt x$,
$$
\begin{aligned}
 S_2(x)&=\sum_{d\le y}(x-d^2)\Lambda(d)
      =2yP(y)-2\int_0^yP(u)\,du\\
      &=\tfrac23x^{3/2}-cx+G(x),\qquad
 |G(x)|\le0.14x^{5/4}+16\sqrt x.
\end{aligned}
$$
The first identity follows by integrating each linear summand. The error bound follows from $2y|F(y)|+2\int_0^y|F(u)|\,du$. In particular the linear terms in $P-S_2$ cancel.

For the other powers use $\vartheta(v)\le v\log4<1.4v$. Isolate exponents 3 and 5. There are at most $(\log_2 x)/2$ odd exponents at least 7 with a term, and each costs at most $x\vartheta(x^{1/7})$. Consequently the normalized deficit satisfies
$$
\begin{aligned}
 D(x)&:=\frac{x^2/2-T(x)}{x^{3/2}}\\
 &\le \frac23+0.05+\frac{0.14}{x^{1/4}}+\frac{16}{x}
       +\frac4{x^{3/2}}\\
 &\qquad+1.4\left(x^{-1/6}+x^{-3/10}
                 +\tfrac12(\log_2 x)x^{-5/14}\right).
\end{aligned}
$$
For $x\ge2^{20}$ all variable terms decrease. At $2^{20}$ the cube, fifth and seventh roots are at most $102,16,8$ respectively. Hence
$$
 D(x)\le \frac23+\frac1{20}+\frac{0.14}{32}
  +\frac{16}{2^{20}}+\frac{4}{2^{30}}
  +1.4\frac{102+16+10\cdot8}{1024}<0.992 . \tag{C}
$$

## 4. Finite prefix and sharp cutoff

The bundled JavaScript checker used integer arithmetic to verify
$$
 D(n)<0.921\quad(1\le n\le2^{20}),\qquad
 D(m^4)<0.917\quad(1\le m\le32).
$$
These finite results are independent of RH. Here is enough detail to reproduce the bounds.

Set $S=2^{48}$. For $z=u/v\in[0,1/3]$, sum the 16 separate floors of $2S z^{2j+1}/(2j+1)$ for $0\le j<16$. The result bounds $S\log((1+z)/(1-z))$ from below with error less than 17. Indeed the rounding costs less than 16 and the remaining series costs at most $2S/(33\cdot3^{33}(1-1/9))<1$. For $2^e\le p<2^{e+1}$ use $e$ times the bound at $z=1/3$ and once at $z=(p-2^e)/(p+2^e)$. The total error in $S\log p$ is below $17\cdot21$.

An integer sieve found 82,025 primes. Two prefix sums give $L_n\le S T(n)$ with $S T(n)-L_n<357n^2$. If $d_n=Sn^2/2-L_n>0$, then
$$
 \max(D(n),0)^2\le d_n^2/(S^2n^3).
$$
The largest upper bounds rounded upward in units of $10^{-9}$ were $847653160$ at $n=613$ for all cutoffs and $840508104$ at $n=625$ for fourth powers. Nonpositive $d_n$ already certifies $D(n)\le0$.

For $t\ge0$, integrate $1-s\le1/(1+s)\le1-s+s^2$ from $0$ to $t$. With $t=4/m^2$ this gives
$$
 \frac{m^8}{2}-m^6\le
 \frac{m^{10}}8\log(1+4/m^2)
 \le \frac{m^8}{2}-m^6+\frac83m^4 .
$$
Thus (A) follows if $D(m^4)<1-8/(3m^2)$. For $6\le m<32$ the right side is at least $25/27>0.917$. For $m\ge32$ it is at least $383/384>0.992$. The finite estimate and (C) prove (A) under RH. Conversely (A) and the lower estimate give assertion 2 immediately, with $B_a=1$ on this tail. The previously checked implication gives RH.

At $m=5$ the checker compares $8(L_{625}+357\cdot625^2)$ with $5^{10}$ times the lower bound for $S\log(29/25)$ at $z=4/54$. The former is strictly smaller. This certifies failure at 5 and proves sharpness of the starting index.

## 5. Alternative integer version in the Lean draft

The draft does not require the numerical explicit formula to handle the following equivalent criterion.
$$
\boxed{\exists b\in\mathbb N_{\ge1}\ \forall m\in\mathbb N_{\ge1},\quad
 (2m^2+1)^{m^{10}}\le (2m^2)^{m^{10}} b^{m^6} C(m^4).}
\tag{D}
$$
In fact, $t/(1+t)\le\log(1+t)\le t$ gives
$$
 \frac{m^8}{2}-\frac{m^6}4\le
 m^{10}\log(1+1/(2m^2))\le\frac{m^8}{2}.
$$
Assertion 4 gives (D) for an integer $b\ge\exp K$. Conversely (D) gives assertion 4 with $K=\log b+1/4$. The same $b$ must work simultaneously at every index.

**The least possible integer base under RH is 3.** Equation (C) and the finite bound give $D(m^4)<0.992<\log 3$ for every $m\ge1$. The upper logarithmic bound therefore gives (D) at $b=3$. The checker compares the actual integer powers at $m=1,2,3,4$ and finds least bases $2,2,3,3$ respectively. In particular $b=2$ already fails at $m=3$. This numerical refinement is on paper and in the finite check. The Lean draft proves the variable-base statements only if its source checks successfully.

## 6. Apéry specialization and formal boundary

The [earlier denominator proof](https://chatgpt.com/library?file_id=libfile_c37a1bcb3aa08191a278845d91330d70&account_id=personal) defines $D_j^{\rm Ap}$ as the least common denominator of the normalized Apéry sums $2a_{0,k}/5$ for $1\le k\le j$. Its finite identity gives
$$
 C(N)=\prod_{2\le n<N}
 \left(\frac{n^2}{\gcd(n^2,D^{\rm Ap}_{n-1})}\right)^{N-n}.
$$
Substitution in (A) or (D) is exact. This arithmetic recoding supplies no independent proof of the inequalities.

The package `CX_PNT_Q_FOURTH_CONVERSE` is prepared against [this snapshot](https://github.com/randogelist/attack-on-stokes/tree/4c91cfd9d429cb8f27652603a74cd608509c8fa2). It is a sibling of `OZDI_asym` and `rh-red`. The entry point is `+CXFourthConverse.main:leanArts`. No change to either parent package is necessary.

| Source | Intended checks |
|---|---|
| `Spine/Integrated.lean` | Ordinary RH implies the one-sided integrated estimate on $\psi$ |
| `Spine/Arithmetic.lean` | The two prefix identities, the lcm product, (B), and the passage to fourth powers |
| `Spine/Integer.lean` | Assertion 4 is equivalent to (D) |
| `main.lean` | `CX_PNT_Q_FOURTH_of_riemannHypothesis`, `rh_iff_cx`, `rh_iff_all_cutoffs`, `rh_iff_uniform_product` and axiom readouts |
| `checks/FourthPrefix.js` | Executed finite verification, with output in `checks/Result.json` |

The package has had static inspection only. No new native work pass, certification, or proof of the conjectural input is claimed.
