# Polynomial root counts modulo primes and the Dedekind zeta line law

**20 December 2026 · B-Tier** · `AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY`

[Full derivation in plain text](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt) · [URH register, Revision 13](https://github.com/randogelist/attack-on-stokes/blob/dadebdb1bfabbe6f6d24b0715063d11792c7d6d6/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L11917) · [Lean sources and evidence](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L563)

For each monic irreducible integer polynomial $f$, count its distinct roots modulo a rational prime $p$. Smooth the difference between that count and $1$ with the project's Laguerre weights. The resulting finite sums, together with the principal zeta term, characterize the line law for all Dedekind zeta functions.

**Status.** The equivalence below is a paper result using classical Dedekind zeta theory. The arithmetic bound it identifies remains open. The Lean checks cited here cover earlier interfaces and conditional implications. The paper reductions and URH remain unverified in Lean.

[Close-prime estimate](#10-from-the-radial-test-to-close-pairs-of-primes) · [4D radial test](#9-four-dimensional-radial-test) · [Fixed polynomial pairs](#a-smaller-polynomial-test) · [Open prime estimate](#7-the-remaining-prime-estimate) · [Lean attachment](#how-the-estimate-enters-lean) · [Character obstruction](#8-where-the-rational-characters-stop)

## 1. Statement

Let $\mathcal F_N$ be the finite set of monic irreducible polynomials in $\mathbb Z[X]$ of degree between $1$ and $N$ whose coefficients have absolute value at most $N$. Put

$$
r_f(p)=\#\{x\in\mathbb F_p\mid f(x)=0\},\qquad
W_f=\deg(f)\bigl(1+\log|\operatorname{disc}(f)|\bigr).
$$

Take the discriminant of a linear monic polynomial to be $1$. Write $L_k=L_k^{(1)}$ for the generalized Laguerre polynomial

$$
L_k(x)=\sum_{j=0}^k(-1)^j\binom{k+1}{j+1}\frac{x^j}{j!}.
$$

For $n\ge1$ put $X_n=\lfloor\exp(4(n-1))\rfloor$. The shift by one matches [the Lean definition of the finite prime sum](#5-project-attachments). Define two real sequences using rational primes only.

$$
\begin{aligned}
A_n&=1-(-3/2)^n
 -5\sum_{p\le X_n}\frac{\log p}{p^3}L_{n-1}(5\log p),\\
D_n(f)&=-5\sum_{p\le X_n}\frac{(r_f(p)-1)\log p}{p^3}L_{n-1}(5\log p).
\end{aligned}
$$

To sample a sequence $a$, let $m=\lfloor\sqrt{\log N}\rfloor$, $d_N=m^2+m$ and write

$$
P_N(z)=\left(\frac{1+z}{2}\right)^{m^2}
       \left(\frac{1+iz}{2}\right)^m
       =\sum_{j=0}^{d_N}u_{N,j}z^j,\qquad
B_N(a)=\sum_{j=0}^{d_N}u_{N,j}a_{N+j}.
$$

Each observation has two real components. The same weights apply to every field. The coefficient window has length $O(\log N)$, while the largest prime cutoff grows exponentially. Finally put

$$
M_N=\max_{f\in\mathcal F_N}\frac{|B_N(D(f))|}{W_f},\qquad
Y_N=\max\bigl\{|B_N(A)|,M_N\bigr\}.
$$

**Theorem (BX-55 and BX-56).** Fix any strictly increasing unbounded sequence of integers $N_\ell\ge2$. The following four statements are equivalent.

1. For every number field $K$, each zero of $\zeta_K$ in the open critical strip has real part $1/2$.
2. There is an absolute constant $C$ such that $Y_N\le C N\log(2N)$ for every $N\ge2$.
3. $\displaystyle\liminf_{\ell\to\infty}\frac{\log(1+Y_{N_\ell})}{N_\ell}=0$.
4. The Riemann hypothesis holds for $\zeta$, and $\displaystyle\liminf_{\ell\to\infty}\frac{\log(1+M_{N_\ell})}{N_\ell}=0$.

Thus once the principal line law is available, the remaining target is

$$
\boxed{\displaystyle
\forall\eta>0\quad\forall\ell_0\quad\exists\ell\ge\ell_0
\qquad M_{N_\ell}\le e^{\eta N_\ell}.}
$$

The scale must work for the whole finite maximum at once. Allowing a different scale for each polynomial would change this statement.

## 2. Why one complex observation detects the nearest zero

Let $F$ be holomorphic in the unit disk with $F(0)\ne0$. Let $R$ be the smallest modulus of a disk zero, or $1$ if there are none. Suppose

$$
t_n=[w^{n-1}]\frac{F'(w)}{F(w)},\qquad
|a_n-t_n|\le C_b b^n\quad\text{for every }b>1,
$$

where $C_b$ is independent of $n$. Then

$$
\lim_{N\to\infty}\frac{\log(1+|B_N(a)|)}{N}=-\log R. \tag{1}
$$

The binomial theorem gives $\sum_j|u_{N,j}|\le1$. Since $d_N=O(\log N)$, the allowed errors remain subexponential after applying $B_N$. When $R=1$, Cauchy's estimate on each smaller circle proves (1).

Suppose $R<1$. Choose $R<r<1$ so the closed disk of radius $r$ contains only the nearest zeros $w_a$. Put $z_a=1/w_a$ and write $m_a$ for their positive multiplicities. Subtract the principal parts of $F'/F$. Cauchy's estimate gives

$$
B_N(t)=-\sum_a m_a z_a^N P_N(z_a)+O_r(r^{-N-d_N}).
$$

All the $z_a$ lie on the circle of radius $1/R>1$. Select a point maximizing $|1+z_a|$ and, among ties, maximizing $|1+iz_a|$. These comparisons determine first the real part and then the imaginary part, so the winner is unique. Neither factor vanishes on that circle.

Relative to the winning weight, a point losing the first comparison contributes at most $\exp(-c m^2+O(m))$. A point losing only the second contributes $\exp(-c m)$. At the winner $\bigl|\log |P_N(z_a)|\bigr|=O(m^2+m)$. Its contribution has modulus $\exp(-N\log R+o(N))$. Both the analytic remainder and the allowed errors are exponentially smaller. This proves (1), including ties among nearest zero moduli.

In particular, (1) holds along the sequence fixed in the theorem, however sparse.

## 3. From an integral generator to a finite prime sum

Fix $f$ of degree $d$, put $K=\mathbb Q[X]/(f)$, and write $\Delta_K$ for the absolute field discriminant. We use the classical continuation and functional equation of $\zeta_K$, its simple pole at $1$, and its entire completion of order one. Define

$$
\phi(w)=3+\frac{5w}{1-w},\qquad
U_K(s)=(s-1)\zeta_K(s),\qquad
t_{K,n}=[w^{n-1}]\frac{(U_K\circ\phi)'(w)}{(U_K\circ\phi)(w)}.
$$

Use the removable value at $1$. The map $\phi$ carries the unit disk onto $\Re s>1/2$. We first prove the following comparison **without any line-law assumption**.

$$
\boxed{\displaystyle |t_{K,n}-A_n-D_n(f)|\le C W_f n.} \tag{2}
$$

The logarithmic derivative of $\phi(w)-1=2(1+3w/2)/(1-w)$ contributes $1-(-3/2)^n$. The other terms come from the logarithmic derivative of the Euler product. Its coefficients with the minus sign removed are

$$
v_K(p^j)=(\log p)\sum_{\substack{\mathfrak p\mid p\\ f_{\mathfrak p}\mid j}} f_{\mathfrak p}
\le d\log p,
$$

where $f_{\mathfrak p}$ is the residue degree. At $j=1$ the multiplier of $\log p$ counts degree-one prime ideals. The factor $5$ and the polynomial $L_{n-1}$ follow by differentiation and

$$
(1-w)^{-2}\exp\left(-\frac{xw}{1-w}\right)
=\sum_{k\ge0} L_k(x)w^k.
$$

Three estimates prove (2).

**Higher powers.** For $\sigma>1/2$ the contribution before composition is bounded by

$$
C d \sum_p (\log p)p^{-2\sigma}\le \frac{C'd}{2\sigma-1}.
$$

Use the geometric series and $-\zeta'(u)/\zeta(u)=O((u-1)^{-1})$ for real $u>1$. With $\sigma=\Re\phi(w)$ we have

$$
2\sigma-1=\frac{5(1-|w|^2)}{|1-w|^2},\qquad
|\phi'(w)|=\frac{5}{|1-w|^2}.
$$

Cauchy's estimate at $r=1-1/(n+1)$ therefore bounds the coefficient by $O(dn)$.

**Primes dividing the polynomial discriminant.** Dedekind factorization identifies $r_f(p)$ with the degree-one count when $p\nmid\operatorname{disc}(f)$. At the remaining primes the discrepancy is at most $d$. Before composition this costs at most $d\log|\operatorname{disc}(f)|$. The circular average of $|\phi'|$ at radius $r$ is $5/(1-r^2)$. Cauchy's integral formula gives an error $O(dn\log|\operatorname{disc}(f)|)$. This also accounts for primes dividing the index of the order generated by the chosen root.

**Truncation.** On $|w|=1/2$ one has $\Re\phi(w)\ge4/3$ and $|\phi'(w)|\le20$. For $p>X_n$ use $p^{-4/3}\le e^{-(n-1)}p^{-13/12}$. Since $\sum_p(\log p)p^{-13/12}$ converges, the dropped coefficient is $O(d(2/e)^{n-1})$. Combining the three errors proves (2).

## 4. Proof of the uniform estimate and its converse

### Necessity

Assume the line law for every Dedekind zeta function. The Euler product excludes zeros in $\Re s>1$. On $\Re s=1$, the inequality $3+4\cos y+\cos(2y)\ge0$ gives, for $x>1$,

$$
\zeta_K(x)^3|\zeta_K(x+it)|^4|\zeta_K(x+2it)|\ge1.
$$

For $t\ne0$, a zero at $1+it$ would make the left side tend to zero as $x\downarrow1$. At $1$ the pole has nonzero residue.

Write the completion, up to a nonzero constant, as

$$
\Xi_K(s)=s(s-1)\Delta_K^{s/2}
\Gamma_{\mathbb R}(s)^{r_1}\Gamma_{\mathbb C}(s)^{r_2}\zeta_K(s).
$$

It is even about $1/2$. By Hadamard factorization, with multiplicities included,

$$
\Xi_K(1/2+z)=C_K z^{m_0}\prod_{\gamma>0}(1+z^2/\gamma^2).
$$

Pairing opposite ordinates cancels the genus-one factors. Evenness removes the linear exponential. For $\rho=1/2+i\gamma$ put $\alpha=(\rho+2)/(\rho-3)$. Then $|\alpha|=1$ and $|1-\alpha|^2=25/(25/4+\gamma^2)$. A conjugate pair contributes

$$
2-2\Re(\alpha^n)\le\min(4,n^2|1-\alpha|^2)
\le C\frac{n^2}{n^2+\gamma^2}
$$

to the logarithmic Taylor coefficient after composition. A central zero contributes $1-(-1)^n$ per unit of multiplicity. Evaluate the logarithmic derivative of the paired product at $s=1/2+n$ to get

$$
m_0+\sum_{\gamma>0}\frac{2n^2}{n^2+\gamma^2}
=n\frac{\Xi_K'(1/2+n)}{\Xi_K(1/2+n)}
\le C n\bigl(\log\Delta_K+d\log(2n)\bigr).
$$

The last inequality uses Stirling's bound and $\zeta_K'/\zeta_K\le0$ on this real ray. To return to $U_K$, remove the factor $s$, the conductor and the gamma factors. Their total logarithmic derivative in $s$ is bounded on $\Re s\ge1/2$ by $C(\log\Delta_K+d\log(2+|s|))$. On the circle used in §3, $|\phi|\le3+5n$. The same average of $|\phi'|$ gives

$$
|t_{K,n}|\le C n\bigl(\log\Delta_K+d\log(2n)\bigr).
$$

The constants are independent of $K$. Since $\Delta_K$ divides $|\operatorname{disc}(f)|$, (2) bounds $|A_n+D_n(f)|$ by $C W_f n\log(2n)$. Taking $f=X$ gives the principal estimate because $D_n(X)=0$. Subtract that estimate, use $W_f\ge1$ and apply the coefficient norm bound on $B_N$. This proves $Y_N=O(N\log(2N))$ for the growing maximum.

### Sufficiency

The uniform estimate implies statement 3. Conversely, fix a number field $K$. An integral primitive generator has a monic irreducible polynomial $f$ that belongs to every sufficiently large $\mathcal F_N$. Along the successful subsequence in statement 3,

$$
|B_N(A+D(f))|\le (1+W_f)Y_N.
$$

By (2) we can apply (1) with $F=U_K\circ\phi$. Its nearest-zero radius must be $1$. Thus there is no zero in $\Re s>1/2$, and the functional equation excludes zeros on the other side of the critical line in the open strip. This proves statement 1. Fixing $K$ before taking the limit avoids interchanging a limit with an infinite maximum.

Finally the case $K=\mathbb Q$ of the necessity argument bounds $B_N(A)$ under the Riemann hypothesis alone. Hence the Riemann hypothesis together with the lower-limit condition on $M_N$ implies statement 3. The converse follows from statements 1 and 2. This proves the theorem.

## 5. Project attachments

### The principal term and AHVRPNT

The principal row is the $K=\mathbb Q$ contribution. The [principal cancellation argument](https://github.com/randogelist/attack-on-stokes/blob/dadebdb1bfabbe6f6d24b0715063d11792c7d6d6/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L8206) explains how the required zero exclusion can follow from the sharp AHVRPNT assumptions and the analytic bridge. The [boundary detector](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/langlands-assembly/LanglandsAssembly/AHVRPNTBoundaryRightZeroDetector.lean#L40) and [native duality implication](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/langlands-assembly/LanglandsAssembly/AHVRPNTBoundaryRightZeroDetector.lean#L67) display the hypotheses explicitly.

For $f=X^2+1$ the difference $r_f(p)-1$ equals the primitive Dirichlet character modulo $4$, including its value at $2$. For a general irreducible polynomial, the good-prime difference counts Frobenius fixed points minus one. For example, $X^3-2$ has a nonabelian splitting field. The principal estimate does not supply the required bounds on this whole family.

### The two inputs for URH

The proof of [BX-57](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L361) assumes the selected completions, a model with continuation inputs and an encoding, the Hecke-to-Grand zero cover, the remaining finite-Hecke coverage and one signed-order case per motive. With these structural data and the classical inputs in §3, URH is equivalent to the conjunction of two arithmetic conditions.

- **Grand.** For each residual encoded datum, apply the lower-limit test in (1) to the existing finite prime Laguerre row. The sequence index in Lean is $n-1$. The tail estimate supplies the admissible error. This gives the energy condition used to construct the Grand image.
- **Dedekind.** Apply statement 3 of the theorem to the literal fields. With an independent principal exclusion, the bound on $M_N$ suffices.

The Grand line law transfers to general Hecke through the assumed cover. The field law controls both Dedekind tags. The remaining finite-Hecke cover and motivic signed orders transfer that law to their respective tags. Conversely, restriction to the Grand and literal Dedekind tags recovers the two tests.

If the [W18 shared lifts and field comparisons](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/main.lean#L21) are already given, they supply the field part once the Grand test succeeds. The alternative field test above avoids choosing a Hecke label for each field when proving URH. It does not construct the cover WX-I02 or the ideal rows. See [BX-58](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L451) for an Euler-logarithm comparison that suffices for the cover and [BX-59](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L502) for the obstruction to reversing the weighted test.

### Lean source index

| Source | Role in the argument |
|---|---|
| [DedekindContinuation and ALL_FIELD_DEDEKIND_RH](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/The_end_of_rh/DedekindRH/Statement.lean#L18) | Fieldwise target and the precise continuation interface |
| [primeCayley](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/langlands-assembly/LanglandsAssembly/GrandRHArithmeticSkeleton.lean#L68) and [finitePrimeLaguerre](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/langlands-assembly/LanglandsAssembly/GrandRHArithmeticSkeleton.lean#L102) | Map, normalization, finite cutoff and polynomial weights |
| [PrimeCayleyContinuationInputs](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/langlands-assembly/LanglandsAssembly/GrandRHNativeAnalyticClosure.lean#L73) and [continuation_taylor_eq](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/langlands-assembly/LanglandsAssembly/GrandRHPoleRegularization.lean#L61) | Continuation, tail and Taylor identification |
| [sparseEnergy_iff_disk_nonzero](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06DiskEnergy.lean#L58) | Exact disk criterion used after (1) |
| [UnitMatch.energy_iff_line](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Unit.lean#L79) and [GrandImage.of_diskMatch](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXI06Grand.lean#L63) | Arithmetic transfer on the encoded range |
| [canonical_iff_of_cover](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Cover.lean#L84) and [full_of_line](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L344) | Tagged-family proof and signed-order argument |
| [W18 checked conclusion](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/main.lean#L21) and [worker receipt](https://github.com/randogelist/test/actions/runs/50572568457/job/156047706666) | Existing conditional theorem with its own inputs |

## 6. The discrepancy alone

**The next arithmetic target is the [one-sided prime estimate](#7-the-remaining-prime-estimate).** It takes a fixed number field and a fixed prime exponent at a time. The proof below explains why separate estimates with field-dependent constants would imply one absolute bound for the growing maximum $M_N$.

Write $\mathrm{PRD}$ for $\liminf_j N_j^{-1}\log(1+M_{N_j})=0$ on the prescribed sequence. Use $U_K(s)=(s-1)\zeta_K(s)$, filled in at the pole. The following equivalence uses no assumption on the zeros of $\zeta_{\mathbb Q}$.

$$
\begin{aligned}
\mathrm{PRD}
&\iff \operatorname{ord}_{\rho}U_K=\operatorname{ord}_{\rho}U_{\mathbb Q}
  \quad\text{for all }K,\ \Re\rho>1/2\\
&\iff M_N=O(N\log(2N)).
\end{aligned}
$$

The [proof of BX-60](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L677) applies the complex observation to the logarithmic derivative of the meromorphic quotient $U_K/U_{\mathbb Q}$ after the Cayley substitution. Combine the two orders at each point first. A surviving nearest pole has nonzero signed residue, so the same unique dominant weight detects it. The equality allows common zeros.

In the reverse direction, reflection cancels the off-line zeros on both sides of the line in the completed products. To bound the remaining pairs, evaluate the logarithmic derivatives at $1/2+n$. Every omitted zero with centered coordinate $z=\rho-1/2$ contributes nonnegative real part because $\Re(n/(n-z))>0$. The on-line sum is bounded by the full real-ray estimate for each field. This recovers the uniform constant in Section 4 after the fixed-field argument.

### A smaller polynomial test

For a prime $\ell$ and a monic polynomial $f$ for which $g(X)=f(X^\ell)$ belongs to $\mathcal F_N$, replace the reading in $M_N$ by

$$
\frac{|B_N(D(g)-D(f))|}{W_g+W_f}.
$$

The maximum of these readings is at most $M_N$. Its lower-limit test is equivalent to $\mathrm{PRD}$. Even separate successful subsequences for each fixed pair suffice. At every rational prime $p$ the new coefficient is

$$
r_g(p)-r_f(p)=
\begin{cases}
0,& \ell\nmid p-1,\\
\displaystyle\sum_{\substack{x\in\mathbb F_p^\times\\f(x)=0}}
\left(\ell\,\mathbf 1_{\{x^{(p-1)/\ell}=1\}}-1\right),& \ell\mid p-1 .
\end{cases}
$$

The zero root cancels. Counting fibers of the power map proves the formula even at bad primes. The restriction to $p\equiv1\bmod\ell$ leaves a power-residue question inside that progression.

Three steps prove sufficiency and lead to the ideal-class test.

1. [Cyclic descent, BX-61](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L752). It suffices to exclude right zeros of $\zeta_L/\zeta_E$ for cyclic extensions of prime degree over arbitrary number fields. In a normal closure, telescope the orders along cyclic subgroups. The finite character identity (94.2) recovers the divisor for every subfield from these cyclic cases.
2. [Kummer generators, BX-62](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L805). Adjoin $\mu_\ell$ to the base. This base change has degree prime to $\ell$. All old nontrivial Hecke factors occur in the new relative product, whose other factors are entire. Multiplication by a suitable $\ell$-th power makes a Kummer generator integral and primitive over $\mathbb Q$, giving the pair $f(X^\ell),f(X)$.
3. [Removal of ramification, BX-63](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L874). Choose an independent Kummer extension matching the local power classes at all ramified finite places, ramified at one fresh place, and complex at each real place. The relative extension over this new field is unramified. Again the original factors occur in an entire product. This leaves ordinary ideal-class characters of prime order on totally imaginary fields. No zero hypothesis for either auxiliary base field has entered.

## 7. The remaining prime estimate

Fix a prime $\ell$ and a totally imaginary number field $T$ containing $\mu_\ell$. Write $A=\operatorname{Cl}(T)$, $h=|A/A^\ell|$, and let $H/T$ be the unramified class field for this quotient. Let $r_T(p)$ count prime ideals of norm $p$ in $T$, and $r_0(p)$ count those whose ideal class belongs to $A^\ell$. Define

$$
\begin{aligned}
c(p)&=h\,r_0(p)-r_T(p)=r_H(p)-r_T(p),\\
S(X)&=\sum_{p<X}(1-p/X)c(p)\log p,\qquad y_-=\max(0,-y).
\end{aligned}
$$

**Open estimate (97.1).** For each such pair and every $\eta>0$, prove

$$
\boxed{\displaystyle \sum_{2\le m\le M} S(m^4)_- \ll_{T,\ell,\eta} M^{3+\eta}.}
$$

The [paper equivalence, BX-64](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L965) identifies this family of bounds with $\mathrm{PRD}$. Only deficits of primes in the power subgroup contribute. Since $T$ contains $\mu_\ell$, a norm-$p$ prime above $p\ne\ell$ requires $p\equiv1\pmod\ell$. Indeed the residue field must contain the $\ell$ distinct roots of unity. When $h=1$ the row is identically zero. One can also use the full class group and count principal prime ideals, with $h$ replaced by the class number.

### How the estimate enters Lean

The relevant expression is

```lean
WX06.WeightedLower (Infrastructure.fieldError H - Infrastructure.fieldError T)
```

Both errors subtract the same simple-pole row. Their difference cancels it **before taking the negative part**. At the primes, [finite character orthogonality](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L932) gives the sum of `ClassTest.coefficient χ p` over all nontrivial $\chi^\ell=1$. At higher prime powers the triangular average costs $O_{T,\ell}(\sqrt N\log(2N))$, which is summable against $N^{-3/2-\epsilon}$. The [fourth-power argument](https://github.com/randogelist/attack-on-stokes/blob/dadebdb1bfabbe6f6d24b0715063d11792c7d6d6/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L10846) uses the second differences of $N S(N)$ to recover the full weighted bound from (97.1).

The [relative completion](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1026) uses the entire product

$$
Q(s)=\prod_{\substack{\chi^\ell=1\\\chi\ne1}}L_T(s,\chi)
     =\frac{\zeta_H(s)}{\zeta_T(s)}.
$$

Use the continued product at common zeros. Its conductor and gamma factors are units on $\Re s>1/2$. This gives the empty pole list for [`Polar.line`](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L222). The converse uses [fixed-strip growth and a contour shift](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1051) for this specific product.

| Lean source | What it supplies | What still has to be proved here |
|---|---|---|
| [`ClassTest.coefficient` and `expansion`](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassSeries.lean#L60), [`mean_tendsto`](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassMean.lean#L80), [`mainTerm_zero`](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassMean.lean#L115) | Class-character sums by norm and a vanishing mean for nontrivial characters | The mean ranges over all ideals. The weighted prime deficit requires a separate estimate. |
| [`row_log` and `row_prime`](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03FieldLog.lean#L23), [`fieldError`](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHInfrastructure/Spine/Fields.lean#L74), [`field_step` and `field_prime`](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHInfrastructure/Spine/Fields.lean#L82) | The two field rows and their prime increments | Identify their difference with the class product, including all prime powers. |
| [`prefixAverage`](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Prefix.lean#L17), [`WeightedLower`](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Weighted.lean#L11) | Exact averaging convention and exponent | Supply (97.1) and formalize the sampling and error transfer. |
| [`Completed`](https://github.com/randogelist/attack-on-stokes/blob/80822da4cd024c6412cd5919dcc9b81fd60f4eba/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandCompleted.lean#L26), [`Polar`](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L128), [`Polar.mellin`](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L199), [`Polar.line`](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L222) | The checked implication from the weighted hypothesis to the line law | Construct the completed finite-order Hecke product and prove its identities. |
| [`GrandTest`](https://github.com/randogelist/attack-on-stokes/blob/741bbba44a6a7b853c5026ebbb31fc31a0de38b3/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProjectAttachment/Spine/Providers.lean#L26), [`CharacterMatch`](https://github.com/randogelist/attack-on-stokes/blob/741bbba44a6a7b853c5026ebbb31fc31a0de38b3/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProjectAttachment/Spine/Characters.lean#L75), [`all_fields_of_lifts`](https://github.com/randogelist/attack-on-stokes/blob/741bbba44a6a7b853c5026ebbb31fc31a0de38b3/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProjectAttachment/Spine/Providers.lean#L54) | The character and weighted alternatives, plus a separate route using field lifts | A lift still needs exact ideal coefficients. Its existence does not follow from the relative estimate. |

## 8. Where the rational characters stop

**[BX-65](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1080).** For any proper extension $H/T$ of number fields, $r_H(p)-r_T(p)$ eventually agrees with a finite sum of rational Dirichlet characters with arbitrary fixed imaginary shifts **if and only if $H/\mathbb Q$ is Galois and abelian**.

For the forward implication, take the normal closure of $H$ and its action on the embeddings of $H$. Remove the functions constant on each fiber over an embedding of $T$. The remaining representation has trace $r_H(p)-r_T(p)$ at good primes. It is faithful because the differences of two basis vectors in each fiber detect every embedding.

A nonidentity commutator and the identity have distinct traces. They both act trivially on the intersection with any fixed cyclotomic field. Chebotarev gives primes of both types in the same progression $p\equiv1\bmod M$ and the same sufficiently short fixed relative interval. A finite sum of the shifts $p^{-it_j}$ varies by arbitrarily little there. It cannot take the two required values. Conversely, in the abelian case delete the characters of $T$ from the characters of $H$.

This applies directly to [`PrimeMatch.low`](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckePrimeTail.lean#L27) at exponent two. [`CharacterPresentation`](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPresentation.lean#L27) uses [a finite product](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandCharacters.lean#L38) with [additive coefficients](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandProducts.lean#L29) and [shifted prime values](https://github.com/randogelist/attack-on-stokes/blob/13fabb6df3c183ea7c160b7e9c75bc7dafb1fbd0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeEulerTwist.lean#L57). Thus this particular relative row cannot use `character_line` in the nonabelian case. The project's [`literal_primitive`](https://github.com/randogelist/attack-on-stokes/blob/6980501e379401ab4a1427c6921e75be034d821e/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCompactGRH.lean#L15) handles the abelian factors. In particular every imaginary quadratic $T$ with $\ell=2$ falls in that case, since complex conjugation acts by inversion and hence trivially on $A/A^2$.

**[A first nonabelian example](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1161).** Take $T=\mathbb Q(\sqrt{-23},\mu_3)$ and $\ell=3$. The splitting field of $X^3-X-1$ gives an unramified cyclic cubic extension after base change to $T$. Hence $H$ contains a Galois subfield with group $S_3$. This example survives the rational character reduction even though $T/\mathbb Q$ is abelian.

### Evidence and scope

[CV-01](https://github.com/randogelist/test/actions/runs/50534149468/job/155927176478), [W16](https://github.com/randogelist/test/actions/runs/50569700233/job/156038601804), [W18](https://github.com/randogelist/test/actions/runs/50572568457/job/156047706666) and [Worker 3](https://github.com/randogelist/test/actions/runs/50575035181/job/156055459581) cover the earlier declarations listed in the [source index](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1182). In particular `Polar.line` and `character_line` printed only the three standard axioms. The reported `all_fields_of_lifts` also uses `RHAX00_FAMILY_DATA`. Sections 6–8 are paper deductions using the stated classical inputs. No native check of those deductions or of (97.1) is claimed.

The arithmetic estimate would give the field part once the principal input is supplied. The independent Grand test in Section 5 remains. The [parent register](https://github.com/randogelist/attack-on-stokes/blob/dadebdb1bfabbe6f6d24b0715063d11792c7d6d6/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L5095) still records seven open obligations for URH.

## 9. Four-dimensional radial test

**[BX-66 through BX-70](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1290) give a sparse test for the open estimate in Section 7.** Fix $T,\ell$ there and keep $Q=\zeta_H/\zeta_T$ in its entire product interpretation. We use a single real reading $P(t)$ built from the same signed coefficients $c(p)$. Its scale $t=r^2/5$ is a squared radius. The heat time stays fixed at $5/4$.

Choose any positive integers $N_l\to\infty$ and any positive integers $J_l\to\infty$ before testing. Define

$$
B_l=\min_{1\le k\le J_l}P(kN_l).
$$

**Open arithmetic condition.** For each fixed pair, prove that some constant $C_{T,\ell}$ satisfies $B_l\ge-C_{T,\ell}$ for infinitely many $l$.

The equivalence on paper is exact. The two possible outcomes for a fixed pair are as follows.

| Zeros of $Q$ | Behaviour of the readings |
|---|---|
| No zero with $\Re s>1/2$ | $P(t)$ tends to $-m_0-\nu/2$, and the block minima have this same limit. |
| At least one zero with $\Re s>1/2$ | For every sufficiently large $l$, some reading in the block is at most $-c_0\exp(\beta N_l)$, with $c_0,\beta>0$. |

The quantities $m_0$ and $\nu$ are defined below. Neither enters the test. The block length can grow arbitrarily slowly. For example, $N_l=2^{2^l}$ and $J_l=l$ are allowed. A lone reading at an arbitrary prescribed scale could suffer phase cancellation. The short list of multiples addresses that problem. The largest prime cutoff still grows exponentially in the scale.

### From the potential to a finite reading

The [project radial operator](https://github.com/randogelist/attack-on-stokes/blob/962208b4bd06854b77e70df0d2f5ecbf7211d6b8/DAI/RH_AHVR_GP_SQUARE_POLE_CLOSURE_B-TIER.txt#L1454) is $L_4=-\Delta_4=-4a\,\partial_a^2-8\,\partial_a$ for $a=|x|^2$. Two choices of radii implement different prime weights.

- At radius $\sqrt p$, the potential $U(r)=S(r^2)$ gives exactly the triangular deficit in Section 7.
- At radius $\sqrt{5\log p}$, the radial oscillator eigenfunction $e^{-r^2/2}L_{n-1}^{(1)}(r^2)$ gives the Laguerre statistic of Section 1 with the source below.

For probability surface measure $\sigma_R$ on the sphere of radius $R$, put

$$
\begin{aligned}
\mu&=\sum_p\frac{c(p)\log p}{\sqrt p}\,\sigma_{\sqrt{5\log p}},\\
G(r)&=\frac1{20\pi^2}\sum_{5\log p<r^2}
\frac{c(p)}{\sqrt p}\left(1-\frac{5\log p}{r^2}\right).
\end{aligned}
$$

The [radial derivative jump](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1327) gives $\Delta_4G=\mu$. Average the potential over dilations,

$$
\overline G(x)=\sum_{j\ge1}2^{-j}G(|x|/\sqrt j).
$$

The sums are locally finite. Taking the Laplacian multiplies the mass of each dilated shell by $j$. Apply the free heat equation to $\Delta_4\overline G$ for time $5/4$ and read the mass per unit $t$. The kernel for one shell of squared radius $5y$ is

$$
K_t(y)=t e^{-t-y}\sum_{q\ge0}\frac{(ty)^q}{q!(q+1)!}.
$$

With the finite prime cutoff this yields the proposed reading

$$
\boxed{\displaystyle
P(t)=\sum_{\substack{j\ge1,\ p\ \mathrm{prime}\\ j\log p\le16t}}
\frac{j}{2^j}\frac{c(p)\log p}{\sqrt p}\,K_t(j\log p).
}
$$

The discarded prime tail is exponentially small. One may also stop the kernel sum at $q=\lfloor32t\rfloor$. The [two error estimates](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1385) use only absolute bounds. Thus the arithmetic test can use finite sums throughout.

### Why the dilation average detects every right zero

For the proof restore all prime powers with the actual coefficients $v(n)$ of $-Q'/Q$ and remove the cutoff. Call the resulting heat reading $F(t)$. With $g(s)=s/(1+s)$ and $D(z)=-(Q'/Q)(1/2+z)$, the [heat transform](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1449) gives

$$
\begin{aligned}
\int_0^\infty K_t(y)e^{-st}\,dt&=g'(s)e^{-y g(s)},\\
\widehat F(s)&=g'(s)\sum_{j\ge1}j\,2^{-j}D(jg(s)).
\end{aligned}
$$

In dimension four the prefactor is exactly $(1+s)^{-2}=g'(s)$. The factor $j$ from the Laplacian completes the derivative of $jg(s)$. A zero $\rho$ of multiplicity $m_\rho$, with $z=\rho-1/2$, therefore contributes

$$
s=\frac{z}{j-z},\qquad \operatorname{residue}=-2^{-j}m_\rho .
$$

Coincident residues add with the same sign. The transformed pole is on the right precisely when $j\Re z>|z|^2$. Each right zero meets that condition for some integer $j$. One fixed dilation would miss zeros outside its disk.

Define the nonnegative rate

$$
\beta=\sup\left(\{0\}\cup
\left\{\frac{j\Re z-|z|^2}{|j-z|^2}
\ \middle|\ Q(\rho)=0,\ z=\rho-1/2,\ j\ge1\right\}\right).
$$

Only finitely many transformed poles lie to the right of any fixed positive vertical line. If $\beta>0$, the leading terms therefore form a finite sum. Simultaneous approximation aligns their phases at some bounded multiple of every $N_l$. The [inversion and phase argument](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1469) gives the exact limit

$$
\lim_{l\to\infty}
\max_{1\le k\le J_l}
\frac{\log(1+[P(kN_l)]_-)}{kN_l}
=\beta.
$$

This proof works even if the original zeros have no rightmost member. It uses a polynomial bound for the higher powers. The sharper asymptotics below use additional fixed-field estimates.

### The two terms in the limiting value

Let $m_0=\operatorname{ord}_{1/2}Q$. For the normal closure of $H$ over $\mathbb Q$, write $\Gamma$ for its Galois group and $\chi$ for the relative permutation character from Section 8. Define

$$
\nu=\frac1{|\Gamma|}\sum_{g\in\Gamma}\chi(g^2).
$$

Assuming the right zero exclusion, [BX-69](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1529) gives, for some $c>0$ depending on the pair,

$$
F(t)=-m_0+O(e^{-ct^{1/3}}),\qquad
P(t)=-m_0-\frac{\nu}{2}+O(e^{-ct^{1/3}}).
$$

The central zero contributes the first term. Removing the rational prime squares contributes the second, by fixed-field effective Chebotarev. In the [smaller cubic example](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1711) of Section 8, the character on $S_3$ takes the values $4,0,-2$. Squaring gives $\nu=(4+3\cdot4-2\cdot2)/6=2$. The predicted prime-only limit is $-m_0-1$ for that quotient.

The [original radial potential](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1624) has the same coefficient. Under the same zero exclusion, as $r\to\infty$,

$$
20\pi^2 G(r)
=-\left(m_0+\frac{\nu}{2}\right)\log(r^2/5)
+C_Q+O_Q(r^{-2}).
$$

The full text gives $C_Q$ with the ramified factors included. It also proves equivalence to temperedness of $\mu$ and to the [one-sided integrability criterion](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1359) for the original potential.

### What remains to prove

The missing arithmetic argument is a lower bound for the block minima, or an equivalent bound for the original potential. Kernel positivity alone gives no such control for a signed source. The [Lean source index](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1727) identifies the arithmetic rows and earlier conditional results. BX-66 through BX-70 are paper deductions without a new native check. They preserve the seven open parent obligations for URH.

## 10. From the radial test to close pairs of primes

**The next arithmetic question can be stated without any zero ordinates, heat kernels or character witnesses.** Keep $c(p)$ from Section 7. At log scale $Y$ let $h=e^{-\sqrt{Y}}$, write $[x]_+=\max(x,0)$ and form

$$
C_\triangle(Y,h)=
\sum_{p<q\le e^Y}
\frac{c(p)c(q)}{\sqrt{pq}}
\left[1-\frac{\log(q/p)}h\right]_+ .
$$

Only distinct primes with $q-p<2ph$ contribute. The variable $h$ in this section denotes a window width. The class-group index is already included in $c(p)$.

**[Open upper bound](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L2063).** At $Y_l=2^l$, prove for every fixed pair $T,\ell$

$$
\boxed{\displaystyle
\lim_{l\to\infty}
\frac{\log(1+[C_\triangle(Y_l,e^{-\sqrt{Y_l}})]_+)}{Y_l}=0 .
}
$$

Equivalently, writing $X=e^Y$, the positive part should eventually be at most $X^\epsilon$ for every $\epsilon>0$ on these scales. The full block argument in Section 9 also permits a zero lower limit on **any** prescribed unbounded sequence of log scales tending to infinity. The ordinary dyadic limit displayed above has a simpler direct proof of sufficiency.

### Direct arithmetic implication

Set $L(x)=\sum_{\log p\le x}c(p)/\sqrt p$, extended by zero to negative $x$, and $D^*(Z)=\sum_{p\le e^Z}c(p)^2/p$. Truncate $L$ at $Z$ to form $L_Z(x)=L(\min(x,Z))$. The overlap length of two intervals gives the exact identity

$$
\frac1h\int_0^{Z+h}|L_Z(x)-L_Z(x-h)|^2\,dx
=D^*(Z)+2C_\triangle(Z,h).
$$

For $X=e^Y$ take the smallest dyadic $Z\ge Y$ and put $h=e^{-\sqrt Z}$. Telescoping the windows costs at most $1+\lfloor Z/h\rfloor$ shifts. Now integrate $u e^{u/2}(1-e^{u-Y})$ against $dL(u)$ on $[0,Y]$. Its two endpoint values vanish. Integration by parts and Cauchy–Schwarz yield

$$
|S(X)|\ll
\sqrt X(1+Y)\,\frac{Z}{\sqrt h}
\sqrt{D^*(Z)+2C_\triangle(Z,h)}.
$$

The diagonal is $O_{T,\ell}(1+Z)$ by elementary estimates, and $Z<2Y$ for $Y>1$. Thus the proposed bound gives $S(X)=O_{T,\ell,\epsilon}(X^{1/2+\epsilon})$. With $X=m^4$ and $\epsilon=\eta/4$, summation gives exactly (97.1). This [direct transfer](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L2083) is independent of the analytic continuation and zero detector used to prove the more general equivalence.

### One compact SOLOBOLO test for AHVR

A complementary route uses the [existing SOLOBOLO function](https://github.com/randogelist/attack-on-stokes/blob/4feba5dbcfca4e7272dc39823af97ef8c45e4ff4/DAI/RH_AHVR_GP_SQUARE_POLE_CLOSURE_B-TIER.txt#L771) $u e^{-u}/\sqrt2$. Cut it to $[0,1]$, reflect and rescale to get $w(u)=(1-u)e^u$ on $[0,1]$, zero elsewhere. Its normalized autocorrelation is

$$
f(t)=\frac{\int w(u)w(u+t)\,du}{\int w(u)^2\,du}.
$$

This one continuous test is supported on $[-1,1]$. Its [Fourier transform](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1784) is positive everywhere and comparable to $(1+u^2)^{-1}$. The comparison permits recovery of the original prime row. The triangular weight in the earlier pair sum has Fourier zeros, so the two weights serve different steps.

Use the [project width](https://github.com/randogelist/attack-on-stokes/blob/4feba5dbcfca4e7272dc39823af97ef8c45e4ff4/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeArithmetic.lean#L24) $\delta_X=1/\sqrt{\log X}$, $s_X(t)=1/2+\delta_X+it$ and let $U$ be the relative completion factor (97.3). With $v(n)$ the coefficients of $-Q'/Q$, set

$$
R_X=\frac1\pi\int f(t)\Re\left(
\frac{U'}U(s_X(t))-\sum_{2\le n\le X}v(n)n^{-s_X(t)}
\right)\,dt .
$$

[The fixed-test theorem](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1835) identifies the desired right zero exclusion with convergence of this one scalar. Even a zero lower limit for

$$
\frac1Y\log\left(1+\sum_{2\le X\le e^Y}\frac{|R_X|^2}{X}\right)
$$

along a prescribed sequence $Y\to\infty$ suffices. The [inversion](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L1867) removes the moving width by an integral operator of norm at most $\sqrt2/3$, followed by a loss $e^{8\sqrt{Y}}$ and polynomial factors. This loss has zero exponential rate on the log scale.

[AHVR's arithmetic theorem](https://github.com/randogelist/attack-on-stokes/blob/4feba5dbcfca4e7272dc39823af97ef8c45e4ff4/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPNT.lean#L16) uses a primitive rational Dirichlet character and its resolvent hypothesis. The [generic Poisson theorem](https://github.com/randogelist/attack-on-stokes/blob/4feba5dbcfca4e7272dc39823af97ef8c45e4ff4/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeSpectral.lean#L137) starts with a supplied family of real ordinates. The missing input is the bound for the actual signed class row in $R_X$. Supplying those real ordinates in advance would assume the conclusion for this product.

### What the twist average establishes

Twist each odd-prime coefficient by the Legendre symbol $(r/p)$, keep the coefficient at two unchanged, and average the complete squared window norm over all residues modulo the product of the odd primes up to $e^Y$. The Chinese remainder theorem removes every mixed term. The [exact average](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L2115) is

$$
\frac{c(2)^2}{2}\,\mathbf1_{\{2\le e^Y\}}
+\sum_{2<p\le e^Y}\left(1-\frac1p\right)\frac{c(p)^2}{p}.
$$

The upper bound for **the particular residue $r=1$** remains open. Even the model $c(p)=1$ has a small twist average and exponentially large energy at $r=1$. The model illustrates the limit of the inference and lies outside the nontrivial class quotients.

The [Montgomery receiver](https://github.com/randogelist/attack-on-stokes/blob/4feba5dbcfca4e7272dc39823af97ef8c45e4ff4/Montgomery_theorem_package/MontgomeryTheoremPackage/Spine/AXWXReceiver.lean#L38) requires its own profile estimates and recurrences. The [quadratic-twist mean-value lemma](https://github.com/randogelist/attack-on-stokes/blob/4feba5dbcfca4e7272dc39823af97ef8c45e4ff4/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L91) controls an average, and the [selected-numerator statement](https://github.com/randogelist/attack-on-stokes/blob/4feba5dbcfca4e7272dc39823af97ef8c45e4ff4/attack-on-zeta-odd/ZetaOddExceptionalPhase.lean#L226) assumes dominance in a different problem. The [source map](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L2159) describes the respective inputs. BX-71 through BX-74 are paper deductions. The arithmetic bound and the seven parent obligations remain open.

Remaining WX endpoints: 7
