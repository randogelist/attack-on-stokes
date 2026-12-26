# An integer recurrence for Dedekind zeros and joint prime splitting

**Research draft · 26 December 2026**

One sequence of signed integers per number field has two uses. Its growth measures the rightmost nontrivial zeros of the Dedekind zeta function. Products of its differences, evaluated at powers of the same integer, give the joint distribution of prime splitting types for any finite list of fields. Both conclusions survive arbitrary bounded errors in the recorded sequence.

The construction uses all prime-ideal powers. For the rational field its only field-dependent product is $\operatorname{lcm}(1,\ldots,n)$. No floating-point evaluation is needed to define a term of the sequence.

## 1. Definition

Let $K$ be a number field of degree $d_K$. The norm of a prime ideal $\mathfrak p$ above the rational prime $p$ is $p^{f_{\mathfrak{p}}}$. Start at $P_K(0)=1$. At step $n=p^a$, with $a\ge1$, multiply by

$$
 p^{b_K(p,a)},\qquad
 b_K(p,a)=\sum_{\mathfrak p\mid p,\ f_{\mathfrak{p}}\mid a}f_{\mathfrak{p}} .
$$

At every other step retain the preceding value. Ramified primes are included. Equivalently

$$
 P_K(n)=\prod_{\mathfrak p,\,r\ge1:\ (N\mathfrak p)^r\le n} N\mathfrak p ,
 \qquad \log P_K(n)=\Psi_K(n).
$$

Here $\Psi_K$ is the usual prime-ideal Chebyshev function. For a positive integer $u$ let $\ell(u)$ be its number of binary digits. Define $D_K(0)=0$ and for $n\ge1$ put

$$
 \boxed{D_K(n)=\ell\!\left(P_K(n)^2(n!)^2\right)-\ell\!\left(n^{2n+1}\right).}
 \tag{1}
$$

The observable is one signed integer. Generating it still requires the indicated local splitting input. It does not by itself compute prime ideal factorizations.

For $K=\mathbb Q$ the two sequences begin as follows.

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $P_{\mathbb{Q}}(n)$ | 1 | 2 | 6 | 12 | 60 | 60 | 420 | 840 |
| $D_{\mathbb{Q}}(n)$ | 0 | -1 | -1 | -2 | 0 | -3 | 0 | -1 |

## 2. Analytic information in one sequence

Write $\Delta D(n)=D(n)-D(n-1)$ and $c=(\log 2)/2$. The transform

$$
 \mathcal D_K(s)=c\sum_{n\ge1}\Delta D_K(n)n^{-s}\qquad(\Re s>1)
$$

continues meromorphically to $\Re s>0$. At every $\rho$ in the open critical strip,

$$
 \boxed{-\operatorname{Res}_{s=\rho}\mathcal D_K(s)
        =\operatorname{ord}_{s=\rho}\zeta_K(s).}
 \tag{2}
$$

At regular points the residue is zero. This statement concerns analytic continuation of an infinite sequence. No finite number of terms is claimed to recover the zeros.

**Proof.** The binary digit error is bounded by one, and Stirling's formula gives

$$
 cD_K(n)=\Psi_K(n)+\log(n!)-(n+1/2)\log n+O(1)
        =\Psi_K(n)-n+O(1).
 \tag{3}
$$

The sequence $e(n)=cD_K(n)-\Psi_K(n)+n$ is bounded, with $e(0)=0$. Hence

$$
 \mathcal D_K(s)=-\frac{\zeta_K'}{\zeta_K}(s)-\zeta(s)
       +\sum_{n\ge1}e(n)\big(n^{-s}-(n+1)^{-s}\big).
 \tag{4}
$$

The last series is locally normally convergent for $\Re s>0$. The simple pole at one cancels. Equation (2) follows, including the central multiplicity. Counting all powers in (1) avoids a separate correction at $s=1/2$.

Let $\Theta_K=\sup_{\rho}\Re\rho$, over nontrivial zeros, and $B_K=\Theta_K-1/2$. By reflection $B_K$ is the supremum of the absolute horizontal displacements. Then

$$
 \limsup_{n\to\infty}\frac{\log(1+|D_K(n)|)}{\log n}=\Theta_K.
 \tag{5}
$$

Indeed the classical fixed-field explicit formula gives $\Psi_K(x)-x=O_K(x^{\Theta_K}\log^2(2x))$. One can truncate at a good height comparable to $x$ and bound the sum of inverse zero moduli up to that height by $O_K(\log^2(2x))$. At integers one may evaluate at the next half-integer, as all prime-ideal power norms are integers. This proves the upper bound. Any smaller exponent would give $D_K(n)=O(n^\alpha)$ for some $\alpha<\Theta_K$. Partial summation would then make $\mathcal D_K$ holomorphic on $\Re s>\alpha$ in its domain of continuation, contradicting (2).

An entirely integer comparison uses

$$
 J_K(n)=\left\lfloor\frac{|D_K(n)|}{\lceil\sqrt n\rceil\,\ell(n)^3}\right\rfloor.
$$

It satisfies $\limsup\log(1+J_K(n))/\log n=B_K$. For $B_K>0$ this follows from (5) along subsequences witnessing positive growth after division, and for $B_K=0$ the explicit upper bound gives $J_K(n)=0$ eventually. Thus

$$
 \mathrm{RH}(\zeta_K)\quad\Longleftrightarrow\quad J_K \text{ is bounded}
 \quad\Longleftrightarrow\quad J_K(n)=0\text{ eventually}.
$$

## 3. Products of differences

Fix fields $K_1,\ldots,K_h$, allowing repetitions, with $h\ge2$. Choose a common finite Galois closure with group $G$. On the embeddings of $K_i$ let $\chi_i(g)$ count fixed points. Fix positive integers $k_1,\ldots,k_h$. All limits below are for fixed fields and exponents.

**Theorem.** One has

$$
 \boxed{
 \lim_{X\to\infty}
 \frac{\displaystyle\sum_{m\le X}\prod_{i=1}^h\Delta D_{K_i}(m^{k_i})}
      {\displaystyle\sum_{m\le X}(\Delta D_{\mathbb Q}(m))^h}
 =\frac1{|G|}\sum_{g\in G}\prod_{i=1}^h\chi_i(g^{k_i}) .}
 \tag{6}
$$

The difference in the numerator is taken at consecutive integers $m^{k_i}$ and $m^{k_i}-1$. The sum runs over all positive integers $m$. No primality filter is used in this readout.

**Proof.** For $m=p$ unramified in the common closure, the cycle lengths of Frobenius on the embeddings are the residue degrees. Thus $b_{K_i}(p,k_i)=\chi_i(\mathrm{Frob}_p^{k_i})$. Subtract consecutive values in (3) to obtain

$$
 \Delta D_{K_i}(p^{k_i})=c^{-1}\chi_i(\mathrm{Frob}_p^{k_i})\log p+O_{K_i}(1).
$$

This also explains why there is no extra $k_i$ factor. A fixed finite set of exceptional primes contributes a bounded amount. In the product the terms containing at least one error contribute $O(X(\log X)^{h-2})$ after summing over primes. Chebotarev and partial summation for the class function $F(g)=\prod_i\chi_i(g^{k_i})$ give

$$
 \sum_{p\le X}^{\rm unram} F(\mathrm{Frob}_p)(\log p)^h
 =\left(\frac1{|G|}\sum_g F(g)+o(1)\right)X(\log X)^{h-1}.
$$

If $m$ is a prime power with exponent at least two, each difference costs $O(1+\log m)$, and there are $O(\sqrt X\log X)$ such $m$. All remaining $m$ together contribute $O(X)$ because none of their positive powers is a prime power. Both errors are $o(X(\log X)^{h-1})$. Replacing every field by $\mathbb Q$ and every exponent by one gives the denominator with leading constant $c^{-h}$. This proves (6) and shows the denominator is eventually positive also for odd $h$.

## 4. What the moments identify

**Arithmetic equivalence.** With $h=2$ and both exponents one, the limit is the inner product of the two permutation characters. Burnside's lemma identifies it with the number of orbits on the product of the two embedding sets. Equivalently it counts the field factors of $K\otimes_{\mathbb{Q}} L$, since the embeddings of this finite étale algebra form precisely that product. In particular

$$
 \lim_{X\to\infty}
 \frac{\sum_{m\le X}(\Delta D_K(m)-\Delta D_L(m))^2}
      {\sum_{m\le X}(\Delta D_{\mathbb{Q}}(m))^2}
 =\|\chi_K-\chi_L\|_G^2\in\mathbb Z_{\ge0}.
 \tag{7}
$$

The limit is zero exactly when $\zeta_K=\zeta_L$. In one direction equality of permutation characters gives isomorphic representations, hence equality of the Artin factors including ramified factors via inertia invariants. In the other direction equality of zeta functions gives equality of the prime coefficients, and Chebotarev gives equality of the characters on every conjugacy class. This is arithmetic equivalence. Field isomorphism need not follow. Rounding (7) to the nearest integer is eventually exact, without a specified first cutoff.

**Joint splitting laws.** For a field of degree $d$ the vector $(\chi(g),\chi(g^2),\ldots,\chi(g^d))$ determines all cycle counts. If $a_r$ denotes the number of cycles of length $r$, then

$$
 \chi(g^k)=\sum_{r\mid k} r a_r,\qquad
 a_r=\frac1r\sum_{k\mid r}\mu(r/k)\chi(g^k).
$$

Formula (6) supplies every mixed moment of these coordinates over any finite list of fields. To get a moment of degree one, insert a second factor from $\mathbb Q$ with exponent one. The degree-zero moment is one. Each coordinate for a field of degree $d$ lies in $\{0,\ldots,d\}$. In that coordinate the polynomial

$$
 L_j(x)=\prod_{\substack{0\le i\le d\\ i\ne j}}\frac{x-i}{j-i}
$$

is the indicator of the value $j$. Products of these polynomials and the mixed moments therefore give the exact probability of every joint cycle vector. Only finitely many moments are needed for fixed degrees. By Chebotarev these are the natural densities of the simultaneous unramified prime splitting types. The joint vector need not distinguish every conjugacy class.

**Example.** For a quadratic field the permutation character takes the values $2,0$ on the two elements of the group. The second moment is two. For two distinct quadratic fields the mixed first-power moment is one, so (7) is two. The moment with a single exponent two and an auxiliary rational field is two, since every group element squares to the identity.

## 5. Robustness and comparison

All analytic residues, growth exponents and moment limits above are unchanged by any bounded perturbation of each observed $D_K(n)$. Such a perturbation adds a holomorphic term on $\Re s>0$ to (4) and changes each difference by $O(1)$. The same proofs apply. More strongly, for known unperturbed arithmetic inputs,

$$
 \zeta_K=\zeta_L\quad\Longleftrightarrow\quad
 D_K(n)-D_L(n)=o(\log n).
$$

Indeed if the characters differ at some group element, along the infinitely many primes of its Frobenius class the difference of the increments has size at least $c^{-1}\log p-O(1)$. This contradicts the small difference of consecutive observations. Equality of zeta functions implies equality of every coefficient of their logarithmic derivatives and hence of the two original sequences.

The field recurrence in the branch used weighted degree-one prime counts. The [existing polynomial-root discrepancy paper](https://github.com/randogelist/attack-on-stokes/blob/6c166c41ff46cc954cdd80314c9c3cc19566f333/DAI/AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY.md) gives another all-field criterion. The focus here is a single integer observation which retains analytic poles under bounded errors and supplies joint splitting statistics through products of differences. The standard inputs are the Dedekind zeta explicit formula, Chebotarev, the Artin formula for permutation representations and the classical characterization of arithmetically equivalent fields. For background see Neukirch, *Algebraic Number Theory*, and Perlis, *On the equation $\zeta_K(s)=\zeta_{K'}(s)$* (1977).

This is a paper derivation. No unconditional bound proving the field hypotheses, executable efficiency estimate, priority claim or Lean verification is asserted.
