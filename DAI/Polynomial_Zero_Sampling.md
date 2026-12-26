# Which polynomial subsequences detect the nearest zeros?

**Research draft · 26 December 2026**

A one-sided sequence of real coefficients of a logarithmic derivative can determine both the distance to the nearest zeros and their total multiplicity. For polynomial sampling there is a precise obstruction. The sampling polynomial, after including the shift contributed by differentiation, must have a root modulo every positive integer.

## 1. Statement

Let $h\in\mathbb Z[X]$ be nonconstant with positive leading coefficient. A polynomial is called **intersective** if for every integer $D\ge1$ there is an $a\in\mathbb Z$ such that $D\mid h(a)$. Only large positive arguments are used below.

Let $F$ be holomorphic in the open unit disk with $F(0)\ne0$, and set

$$
 c_k=[w^k](F'/F),\qquad C_k=c_k+e_k,\qquad
 \limsup_{k\to\infty}|e_k|^{1/k}\le1.
$$

Write $r$ for the least modulus of any zero in the disk, with $r=1$ if there is none. For $r<1$, let $M$ be the sum of the multiplicities of all zeros on the circle of radius $r$. Write $x_+=\max(x,0)$.

**Theorem.** The following three conditions are equivalent.

1. The polynomial $h$ is intersective.
2. For every $F$ and every allowed error sequence one has
   $$
   \lim_{J,H\to\infty}\ \max_{J<j\le J+H}
   \frac{\log(1+(-\Re C_{h(j)-1})_+)}{h(j)}
   =-\log r.
   \tag{1}
   $$
3. For every $F$ with $r<1$ and every allowed error sequence one has
   $$
   \lim_{J,H\to\infty}\ \max_{J<j\le J+H}
          \big(-r^{h(j)}\Re C_{h(j)-1}\big)=M.
   \tag{2}
   $$

Both $J$ and $H$ run over integers and tend to infinity independently. Thus the intervals may start arbitrarily far out compared with their lengths. The length needed for a prescribed accuracy may depend on $F$.

**Example.** Sampling at $k=j^2-1$ uses $h(j)=j^2$ and always works. Sampling at $k=j^2$ uses $h(j)=j^2+1$ and can miss the entire signal, since that polynomial has no root modulo three. All indices $k=j^d-1$ with fixed $d\ge1$ work.

## 2. Necessity

If $h$ has no root modulo $D$, take any $0<r<1$ and put $F(w)=1-(w/r)^D$. Its $D$ nearest zeros are simple, with modulus $r$. Expanding the logarithmic derivative gives

$$
 \frac{F'(w)}{F(w)}=-D\sum_{\nu\ge1}r^{-D\nu}w^{D\nu-1}.
$$

With zero errors every sampled coefficient vanishes. The two asserted outputs would have been $-\log r>0$ and $D>0$. This disproves both universal identities for that $h$.

## 3. Uniform recurrence of the phases

Suppose $h$ is intersective. For any real $\theta_1,\ldots,\theta_d$ and positive weights $m_\ell$ with sum $M$, put

$$
 S(j)=\sum_{\ell=1}^d m_\ell\cos(2\pi h(j)\theta_\ell).
$$

For every $0<\epsilon<M$, the inequality $S(j)>M-\epsilon$ holds somewhere in every sufficiently long integer interval.

To prove this choose an integer $L$ and the trigonometric polynomial

$$
 P_L(x)=\prod_{\ell=1}^d
 \left(\frac{1+\cos(2\pi x_\ell)}2\right)^L .
$$

Its Fourier coefficients are nonnegative. Its constant coefficient is at least $(2L+1)^{-d}$ because the central coefficient is the largest of the $2L+1$ normalized binomial coefficients in each coordinate. If $S(j)\le M-\epsilon$, some cosine is at most $1-\epsilon/M$, and hence

$$
 P_L(h(j)\theta)\le(1-\epsilon/(2M))^L.
$$

Choose $L$ so large that this is smaller than half the stated lower bound on the constant coefficient. Among the finitely many frequencies $v\cdot\theta$ of the expansion choose a common denominator $D$ for all rational ones. If necessary take $D=1$. Fix $a$ with $h(a)\equiv0\bmod D$ and restrict to $j=a+Dn$. The rational frequencies contribute their entire nonnegative coefficients on this progression.

Each irrational frequency $\xi$ gives a polynomial $\xi h(a+Dn)$ with irrational leading coefficient. Its exponential has mean tending to zero uniformly over the start of intervals of length tending to infinity. In degree one this follows from the geometric series. In higher degree use van der Corput's inequality with fixed differencing length $T$. The squared absolute mean is bounded by $O(1/T)$ plus a finite weighted sum of absolute means of nonzero fixed differences, with endpoint errors tending to zero. Each difference has degree one lower and irrational leading coefficient. Induction, followed by $T\to\infty$, proves uniformity.

Every interval of length $H$ contains $H/D+O(1)$ terms of the progression with consecutive $n$. The mean over these terms is therefore eventually larger than half the constant-coefficient bound. This contradicts the estimate for an interval with no return. In particular these returns have bounded gaps for each fixed $\epsilon$.

## 4. Reading the poles

For $r<1$ list the distinct nearest zeros as $r e^{2\pi i\theta_\ell}$ with multiplicities $m_\ell$. Choose $R$ strictly between $r$ and the next zero radius or the unit boundary. Subtract the simple fractions $m_\ell/(w-r e^{2\pi i\theta_\ell})$ from $F'/F$. Cauchy's estimate for the holomorphic remainder on $|w|=R$ gives, for positive integers $k$,

$$
 -r^k\Re C_{k-1}=\sum_\ell m_\ell\cos(2\pi k\theta_\ell)
               +O((r/R)^k)+o(1).
$$

The final error tends to zero because $r<1$ and the additive errors grow subexponentially. This calculation explains the shift by one. The bound by $M$ and the returns of Section 3 prove (2), since the least sampled $h(j)$ tends to infinity with $J$. Taking $\epsilon=M/2$ gives a sample with $-\Re C_{h(j)-1}\ge (M/3)r^{-h(j)}$ in every sufficiently late long interval. This and the matching upper bound prove (1). When $F$ is zero-free, $F'/F$ is holomorphic throughout the disk, so Cauchy's estimate at every radius below one proves (1) with value zero.

## 5. Application to finite prime sums

Here is one way to compute permitted coefficients. Assume an analytic germ

$$
 F(w)=P(s(w))L(s(w)),\qquad s(w)=3+\frac{5w}{1-w},
$$

with the holomorphic continuation and nonzero center of Section 1. Suppose $-L'/L=\sum_{n\ge2}\Lambda(n)n^{-s}$ near $3$ and $S=\sum_{n\ge2}|\Lambda(n)|n^{-5/4}<\infty$. Write $B_k=[w^k]\,\frac{d}{dw}\log P(s(w))$, assuming both factors regular and nonzero at the center. Set

$$
 C_k=B_k-5\sum_{2\le n\le6^k}\frac{\Lambda(n)}{n^3}L_k^{(1)}(5\log n).
$$

The Laguerre generating function $(1-w)^{-2}\exp(-xw/(1-w))$ gives the exact $c_k$ when the cutoff is removed. On $|w|=1/6$ one has $\Re(w/(1-w))\ge-1/7$. Hence $|L_k^{(1)}(x)|\le(36/25)6^k e^{x/7}$ for $x\ge0$. Since $3-5/7-5/4=29/28$,

$$
 |C_k-c_k|\le (36/5) S\,6^{-k/28}.
$$

Both formulas apply. They measure zeros of the specified disk function. To attribute the result to a family of arithmetic functions one still needs the correct analytic continuation and zero identification for that family.

**Context and status.** The square specialization comes from the branch's Dirichlet-to-Grand reduction. The polynomial classification uses classical tools from uniform distribution and the theory of intersective polynomials. For background see Kuipers and Niederreiter, *Uniform Distribution of Sequences*, and Kamae and Mendès France, *Van der Corput's difference theorem* (1978). The classification and multiplicity formulas here are paper arguments. A separate [Lean module](https://github.com/randogelist/attack-on-stokes/blob/269e175f04ea20cd34f193b3fe25734124027f8c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/DirichletToGrand/main.lean#L101-L116) states conditional square-index reductions.
