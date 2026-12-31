# R5 liminf and prime-root certificates

The shell test for ordinary Collatz only needs a small miss fraction at arbitrarily large scales. This directory also connects that test to the project's Prime Root Theorem (PRT) and to its finite orbit certificates. The existence of the required family of witnesses remains open.

## R5 with one shell per precision

At scale $m\ge2$ put $q=2^{m-2}$. Among $3i+2$ with $q\le i<4q$, let $J_m$ count the starts that have not reached 1 by the ordinary deadline

$$
T_m=\left\lceil3m\log2/\log(4/3)\right\rceil+\lceil m^{2/3}\rceil.
$$

The original definition uses integer comparisons for both ceilings. Let $F_m=J_m/(3q)$. The [liminf module](Liminf.lean) proves

$$
(\forall k\ge1\ \exists m\ge k:\ kJ_m<3q)
\quad\Longleftrightarrow\quad
\liminf_m F_m=0
\quad\Longrightarrow\quad
\text{ordinary Collatz}.
$$

Indeed, [linear amplification](../Spine/Amplification.lean) turns any permanent failure at $n$ into a lower bound $F_m>1/(Dn)$ at every sufficiently large scale, for a fixed positive $D$. This contradicts a vanishing liminf. The argument does not require the separate sharp clock law, the convergence of $F_m$, Rozier LBH or a prime distribution estimate.

## CRT and the R5 liminf

[CRT](CRT.lean) is the prime number theorem sought for these same R5 shells. Its witness form uses one cutoff per precision. Write $W_X$ for the log-weighted prime-root mean defined below. For every integer $k\ge1$, find $X\ge\max(2,k)$ and $m\ge X$ satisfying both inequalities at **the same cutoff**.

$$
\begin{aligned}
W_X(F_m/2)&\ge 1/25,\\
W_X(u)&<1/25\qquad\text{for all }1/(2k)\le u\le1/2.
\end{aligned}
$$

The first line uses the exact fraction and deadline of `CX_0`. The second line concerns only the prime sum. Since $0\le F_m\le1$, these comparisons force $F_m/2<1/(2k)$. Thus this same $m$ satisfies $kJ_m<3q$. The proof uses no prior convergence assumption. The existence of witnesses at **all** precisions is open.

| Lean result | Meaning |
|---|---|
| `CRTWitness.integer` | One witness gives the original integer test on the same shell. |
| `CRT.to_liminf` | CRT implies $\liminf_m F_m=0$. |
| `CRT.close` and `CRT.certificates` | CRT implies ordinary Collatz and supplies orbit certificates at every precision. |
| `CRT.iff_lowerBound` | Under uniform separation, CRT is equivalent to hitting $1/25$ at arbitrarily large cutoffs with $m\ge X$. |
| `CRT.iff_liminf` and `CRT.of_CX_0` | With uniform separation and cofinal zero-phase mass, the vanishing liminf suffices to construct CRT witnesses. In particular full `CX_0` suffices. |

[The first example](FirstCRT.lean) uses $k=1$ and $X=m=3$. The six starts $8,11,14,17,20,23$ all hit by time $25$. The only root through 3 is 3, giving $W_3(0)=\log(3)/18$ and $W_3(1/2)=-\log(3)/36$. This proves just the first precision.

**Analytic boundary.** `CRT.UniformGap` requires that for each fixed $k$, every sufficiently large cutoff separates the whole indicated phase interval. The fixed-phase BX-38 inputs supply `CRT.ZeroMass` in [main.lean](main.lean). They do not prove this uniform estimate in the formalization. The original window test below avoids that extra estimate by keeping the same shell over all cutoffs in a finite window. Neither prime distribution statement supplies the Collatz-specific lower bound.

## Two roles of prime roots

[OrbitCertificates.lean](OrbitCertificates.lean) uses the [existing Boolean verifier](../../../CollatzDeltaOne/PrimeTransfer/Agreement/FiniteTest.lean). A vanishing liminf supplies a certificate at each positive precision. The [cofinal criterion](../../../CollatzDeltaOne/PrimeTransfer/Main.lean) identifies ordinary Collatz with certificates at unbounded precisions. The [Rozier implication](../../../CollatzDeltaOne/Monks/RozierLBH/main.lean) also gives that family under LBH. These are existence statements. A certificate at a single precision does not establish Collatz.

[main.lean](main.lean) imports the actual [BX-38 Bernoulli theorem](../../../../../AnnihilatorPNT/AnnihilatorPNT/Spine/BernoulliPNT.lean). It checks that both implementations select exactly the same prime roots. With $B_2(t)=\{t\}^2-\{t\}+1/6$, it uses the original weight

$$
W_X(u)=X^{-1}\sum_{r\le X,\ r\ \mathrm{root}}(\log r)B_2(ru).
$$

The [common phase condition](PhaseWindow.lean) requires

$$
\exists X_0\ \forall L\ \exists m\ge L\ \forall X\in[X_0,L]\cap\mathbb N:
\quad W_X(F_m/2)>1/12.
$$

Halving places the phase in $[0,1/2]$ and eliminates aliasing at 1. The same $m$ serves every root and cutoff in a window. This uses a different test from the single moving cutoff with logarithmic weights in (P22) of the prime transfer note.

Under the four explicit BX-38 inputs, the fixed zero phase has limit $1/6$ and every fixed positive phase in that interval has limit at most $1/36$. The [rational bound](RationalGap.lean) uses the sign for denominators 2 through 5 and the radical bound from 6 onward. Irrational phases have limit zero. Fixed-cutoff continuity gives one window from sufficiently small misses. Conversely, take a cluster point of the chosen phases. Each fixed cutoff above $X_0$ eventually occurs in every window, so the value there at the cluster point is at least $1/12$. Fixed-phase separation forces the cluster point to be zero.

The four inputs are weighted irrational equidistribution, the fixed-modulus progression law, the finite unit moment identity and negligible removed prime log mass. The constant phase condition is proved in the module. The window criterion is equivalent to the vanishing liminf under those inputs. The prime theorem alone does not establish the windows.

## Check target

Use package `Local_bin/CollatzDeltaOne` and `+CollatzMonks.R5.Certificate.main:leanArts` on Lean 4.33.0. Read the theorem types together with the axiom reports. A theorem argument never appears in the list of axioms.
