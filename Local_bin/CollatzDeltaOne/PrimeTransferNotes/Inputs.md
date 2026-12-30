# Inputs and notation for the prime-transfer notes

The labels in these notes refer to *CollatzDeltaOne and URH — Prime classes and the lower bound (48)*, B-Tier revision 4, 30 December 2026. This page summarizes the inputs so readers can identify the assumptions without the original working manuscript. The labels identify arguments in that manuscript. They are separate from the numbered equations in each note.

## Density and clocks

Let $\tau(n)$ be the number of ordinary Collatz steps to the first visit to 1, with value $\infty$ when no visit occurs. The ordinary step divides even integers by 2 and sends odd integers to $3n+1$. The shortcut step $H$ divides the latter result by 2 as well. A shortcut trail through time $L$ contains the starting value and its first $L$ iterates. Two trails may intersect at different times.

Write $\delta_1$ for the natural density of success and $b=1-\delta_1$ for the density of failure. The open question WX02 asks whether $b=0$. Define the finite deadline indicator

$$
d(n)=\mathbf{1}_{\{\tau(n)>8\lceil\log_2 n\rceil\}}.
$$

A late success contributes to $d(n)$ and does not contribute to the failure indicator. The [Lean definitions](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Pairs.lean) specify the deadline and the prime lists.

| Input | Meaning used here |
| --- | --- |
| AX1 | The deadline miss fraction tends to $b$. The central clock calculation additionally uses a continuous normal limit for the finite clocks, of total mass $\delta_1$, centered at $3\log X/\log(4/3)$ on the square-root logarithmic scale. |
| AX2 | For each shift in the polynomial range used by the pairing proof, the proportion of residues modulo $2^t$ that fail to agree at step $t$ in both shortcut state and odd-step count is at most $t^{-1/2+o(1)}$, uniformly in the shift. |
| P25 | On each interval of at most $L$ positive integers, the sum of $(\mathbf{1}_{n\equiv2\bmod3}-1/3)\mathbf{1}_{\tau(n)\le T}$ is $O(L/(1+\log L)^4)$. At infinite time the second factor means eventual success. |
| P26 | The disagreement bound used for larger shifts $h$ is $O(\min(1,\sqrt{(1+\log(2+h))/t}))$ with the same state and odd-count comparison as AX2. |

The [pairing note](Prime-transfer-pairing.md) states where these estimates enter. Section 4 of the [frontier note](Prime-transfer-frontier.md#4-a-quantitative-test-on-the-multiples-of-five) also gives an elementary bound on multiples of five that uses neither a clock limit nor a shift estimate.

## Prime and sieve tests

* **P9, P11 and P24.** Let $p_n$ be the $n$th prime. The Euler product selects $p_n$ when the **index** $n$ is late. The local moment test concerns boundedness of the integrals of powers of its modulus on approaching real part 1 from the right. P23 assumes reciprocal summability of omitted primes, so deleting those factors preserves the finiteness test. The [moment note](Prime-transfer-moment.md) gives the other hypotheses used at the boundary.
* **P15 and P16.** The three-factor sample uses late squarefree integers in $[X,2X)$ with all prime divisors at least $X^{4/25}$ and at most three prime factors. The [sieve note](Prime-transfer-arithmetic.md#1-the-same-three-factor-sample) states the level and weights used to bound the normalized count.
* **P35 and P37.** Let $R$ be the odd primes after removing the least prime factors of $2^p-1$ for odd primes $p$. Take the two lists from $R$ in $[A,2A)$ and $[B,2B)$ with $A=2^{m^3}$ and $B=2^{m^4}$. Transfer requires the mean of $a_p c_q(d(pq)-b)$ to tend to zero uniformly over coefficients bounded by 1 in modulus. If the lists are populated, the column averages $u_q$ of $d(pq)$ then give $J_m=\mathbb E_q u_q(1-u_q)\to b(1-b)$. The disagreement probability of two independent row choices in the same column is exactly $2J_m$.
* **P38.** In each shell $X=2^\ell$, take the semiprimes $pq\in[X,2X)$ with $p<q$ both in $R$ and $2^{\lceil\ell^{3/4}\rceil}\le p<2^{\lfloor e\ell^{3/4}\rfloor}$. The shell input used in the notes is that the late count multiplied by $\log X/X$ tends to $b$. This is the statistic $B_m$ in the [two-sample calculation](Prime-transfer-arithmetic.md#4-what-would-actually-imply-density-one).

The labels P35 and P38 refer to different samples. The existence of $\delta_1$ alone supplies neither estimate. For the Lean versions, inspect the hypotheses of [Precision](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Precision.lean) and [Main](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Main.lean).
