# FRONTIER_WITNESS

**Moving prime frames and finite tests for odd-zeta derivative rows**  
20 December 2026 · Discussion · Mathematical statement and proof

A single set of 16 prime roots can serve two purposes. The Fourier matrix gives stable sampling on a logarithmic grid. The derivative matrix detects whether all 16 coefficients of a specified block vanish. The estimates for the two matrices are different.

| Result | Scope | Evidence |
|---|---|---|
| Moving frame | Every sufficiently large dyadic interval, with the progression range below | Unconditional paper derivation |
| Finite example | 16 roots between $2^{50}$ and $2^{51}$ | Exact integer checks and analytic matrix bounds |
| Derivative test | Any translated $4\times4$ block after rescaling | Paper derivation |
| Relation-sensitive vanishing | All nonconstant rational polynomials in the jets | Open, equivalent to OZDI |

## 1. Moving-frame theorem

For an odd prime $p$, let $F(p)$ be the least prime divisor of $2^p-1$. A prime root is an odd prime outside the image of $F$. All logs are natural unless a base is indicated.

Fix a positive integer $M$ divisible by $4$, $A\ge0$ and $C,D>0$. Write $L=\log X$. For all sufficiently large $X$ and every pair of integers $k\ge2$, $1\le d\le L^C$ with $q=M^k\le L^A$, one can choose prime roots
$$
X<r_0<\cdots<r_{d-1}\le2X,\qquad
r_j\equiv1\pmod q,\qquad F(r_j)>r_j\sqrt{\log r_j}
$$
such that for $t_j=\log_2(r_j/X)$ and $V_{jm}=d^{-1/2}e^{2\pi i m t_j}$, $0\le j,m<d$,
$$
\boxed{\|V^*V-I_d\|_{\rm op}\ll_{M,A,C,D} L^{-D}.}
$$

**Arithmetic input.** For fixed $B\ge0$, let $X\le y\le2X$ and $X/L^B\le h\le X$. The number of eligible roots in $(y,y+h]$ is
$$
\frac{h}{\varphi(q)L}\bigl(1+O_{M,A,B}(L^{-1/2})\bigr).
$$
Here are the three terms of the count, as derived in §§2 and 7 of the companion moving-frame note.

1. Siegel–Walfisz at both endpoints gives the total number of primes in the progression with relative error $O(1/L)$. Take an absolute error exponent larger than $A+B+2$.
2. The order of $2$ modulo $F(r)$ is $r$, hence $F(r)=ar+1$ for some even $a\ge2$. For $a\le\sqrt{\log(3X)}$ apply the translated two-form upper sieve to $qn+1,aqn+a+1$. The excluded count is $O_M(h/(qL^{3/2}))$, using the bounded mean of $w(a)=(a/\varphi(a))^2$.
3. For nonroots $r=F(s)$, the finitely many $s\mid M$ eventually disappear. Otherwise $r=qms+1$. For $m>L^{B+1}$, the bound $s\le3X/(qL^{B+1})$ and the single output per predecessor give $O(h/(qL^2))$ exclusions. For smaller $m$, sieve $s,qms+1$ in a translated interval of length $h/(qm)$. Summing costs $O_{M,B}(h\log L/(qL^2))$ since $\sum_{m\le T}w(m)/m\ll\log(2T)$.

**Sampling step.** Choose one root in each cell $j/d<t_j\le j/d+\varepsilon$ with $\varepsilon=L^{-(C+D)}$. Each cell has physical length at least $X\log(2)\varepsilon$, so the count applies for $B>C+D$. Multiply each row by a unit phase to center the frequencies at $(d-1)/2$. The centered matrix on the exact grid $j/d+\varepsilon/2$ is unitary. By Taylor expansion the perturbation at order $n\ge1$ has norm at most $b^n/n!$ with $b=\pi(d-1)\varepsilon/2$, because the row displacements are at most $\varepsilon/2$ and the absolute centered frequencies at most $(d-1)/2$. Thus the perturbation has norm at most $\eta=e^b-1$ and the Gram error at most $2\eta+\eta^2$. This proves the theorem without RH or GRH.

## 2. A certificate that persists as the frame moves

Take $d=16$ and impose the cell tolerance $\varepsilon\le1/16384$. This holds eventually in §1. It is also directly checkable at a specified scale. Put $s_j=\log(r_j/X)$ and define the centered derivative matrix
$$
C_{j,(i,m)}=s_j^m e^{-2i s_j},\qquad 0\le i,m\le3.
$$
Here $i$ is an integer index. For every such frame, independently of $X$,
$$
\boxed{0.997I_{16}\preceq V^*V\preceq1.003I_{16},
\qquad |\det C|>2^{-479}.}
$$

The first estimate follows from $(1-\eta)^2$ and $(1+\eta)^2$ with $b\le15\pi/32768$. For the second, adjacent $s_j$ differ by more than $\log(2)(1/16-1/16384)>1/24$. Multiply the rows of $C$ by $e^{6s_j}$ and order the blocks by the exponents $0,2,4,6$. The determinant of $e^{s_j z_l}$ on increasing nonnegative nodes is at least the product of the two Vandermonde determinants divided by $\prod_{j=0}^{15}j!$. This follows by keeping powers $0,\ldots,15$ in the Cauchy–Binet expansion of the exponential series, whose other terms are nonnegative by generalized Vandermonde positivity. Let four parameters coalesce at each exponent after dividing by their within-block Vandermonde factors. The resulting derivative columns acquire factors $1/m!$. Restoring those factorials and the row scalings gives
$$
|\det C|\ge 2^{-96}24^{-120}12^4\,768^{16}
=2^{-320}3^{-100}>2^{-479}.
$$
The products use $\prod_{m=0}^3m!=12$ and $\prod_{0\le i<l\le3}2(l-i)=768$. The log-node Vandermonde contributes at least $24^{-120}\prod_{j=0}^{15}j!$.

**Quantitative consequence.** Since $0\le s_j\le\log 2<1$, all entries of $C$ have modulus at most one. Therefore $\|C\|_F\le16$ and
$$
\boxed{\sigma_{\min}(C)\ge|\det C|/16^{15}>2^{-539}.}
$$
This conservative estimate is uniform in the centered coordinates. The original columns can have very different magnitudes at large $X$.

### Exact instance

Take $X=2^{50}$ and $q=18480^2=341510400$. For $j=0,\ldots,15$, set $r_j=1+qn_j$ with the following $n_j$ in row order.
$$
\begin{matrix}
3296834&3442795&3595217&3754387\\
3920615&4094193&4275457&4464764\\
4662424&4868849&5084405&5309518\\
5544591&5790068&6046422&6314107
\end{matrix}
$$
The checker IntegerChecks.cjs verifies primality by order witnesses for all prime factors of $q$, even order of $2$ to exclude any odd-prime predecessor, and $F(r_j)>1024r_j$ by 8,192 modular exclusions. With $N=16384$ it checks
$$
2^{50N+jN/16}<r_j^N\le 2^{50N+jN/16+1}.
$$
These are exactly the cell inequalities used above. The integer example requires no asymptotic threshold.

## 3. What the witness detects

Let $\alpha=(\alpha_{i,m})_{0\le i,m\le3}$ and put
$$
B_\alpha(r)=\sum_{i,m=0}^3 \alpha_{i,m}\frac{(-\log r)^m}{r^{2i+3}}.
$$
Use $U=\log X$ and the invertible triangular change of coordinates
$$
c_{i,l}=X^{-2i}\sum_{m=l}^3(-1)^m\binom ml U^{m-l}\alpha_{i,m}.
$$
Expanding $(-U-s_j)^m$ gives $r_j^3B_\alpha(r_j)=(Cc)_j$. Thus the single scalar test obeys
$$
\boxed{\sum_{j=0}^{15} r_j^6|B_\alpha(r_j)|^2
\ge 2^{-1078}\|c\|_2^2.}
$$
In particular all 16 readings vanish exactly if $\alpha=0$. Shifting the index block to $(4a+i,4b+m)$ multiplies each reading by $r_j^{-8a}(-\log r_j)^{4b}\ne0$. Divide this known factor out before applying the quantitative inequality.

For exact injectivity alone, any 16 distinct primes suffice by the same positive determinant argument. An elementary choice is
$$
5,13,29,37,53,61,101,109,149,157,173,181,197,229,269,277.
$$
They are $5\bmod8$. Each has even order of $2$ by the supplementary law of quadratic reciprocity and is therefore a root. The narrow Fourier bounds above belong to the logarithmically spaced frame.

## 4. The open OZDI implication

Let $Z_{k,m}=\zeta^{(m)}(2k+3)$. For every nonconstant rational polynomial $P$ in finitely many variables $X_{k,m}$, choose the lexicographically first block $(4a+i,4b+m)$ meeting its variable support. Set $\alpha_{i,m}=\partial_{4a+i,4b+m}P(Z)$, assigning zero to unused coordinates. Use the same fixed 16 primes from §2 for every polynomial and set $\mathcal W(P)=\sum_j r_j^6|B_\alpha(r_j)|^2$.

Then
$$
\mathrm{OZDI}\quad\Longleftrightarrow\quad
\forall P\text{ as above},\quad P(Z)=0\ \Longrightarrow\ \mathcal W(P)=0.
$$
If the jets are algebraically independent there is no such relation. Conversely, a nonzero relation of least total degree has a nonzero evaluated partial for every occurring variable. Each such partial is a nonzero polynomial of lower degree in characteristic zero. The selected block contains one, so §3 gives $\mathcal W(P)>0$, a contradiction.

**Open obligation.** Derive projected vanishing from $P(Z)=0$ for every $P$. The number of prime samples is fixed. Polynomial degree, coefficient heights and jet indices remain unbounded. Vanishing of the sum over all blocks does not imply vanishing of the selected block without an extra argument.

### Provenance

The moving-window and determinant arguments expand the project note FRONTIER_PRIME_Moving_Frame.md. The [prime-root project](https://github.com/randogelist/attack-on-stokes/blob/d2d9a368ffe31b32074be5444f51af955c83cbe0/attack-on-primes/PRIME_ROOT_THEOREM.md) gives the predecessor identities. The [RH-RED window](https://github.com/randogelist/attack-on-stokes/blob/d2d9a368ffe31b32074be5444f51af955c83cbe0/rh-red/prime-root/RHRedPrimeRoot/Spine/Window.lean) is the existing fixed-ratio reference. The dyadic refinement here uses Siegel–Walfisz and the local upper sieve. No native Lean verification of FRONTIER_WITNESS is claimed.
