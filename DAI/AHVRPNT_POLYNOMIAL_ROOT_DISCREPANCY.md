# Polynomial root counts modulo primes and the Dedekind zeta line law

**20 December 2026 · B-Tier** · `AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY`

[Full derivation in plain text](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt) · [URH register, Revision 13](https://github.com/randogelist/attack-on-stokes/blob/dadebdb1bfabbe6f6d24b0715063d11792c7d6d6/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L11917) · [Lean sources and evidence](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt#L563)

For each monic irreducible integer polynomial $f$, count its distinct roots modulo a rational prime $p$. Smooth the difference between that count and $1$ with the project's Laguerre weights. The resulting finite sums, together with the principal zeta term, characterize the line law for all Dedekind zeta functions.

**Status.** The equivalence below is a paper result using classical Dedekind zeta theory. The arithmetic bound it identifies remains open. The existing Lean checks cover the underlying interfaces and conditional implications. They do not verify this derivation or prove URH.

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

The [parent register](https://github.com/randogelist/attack-on-stokes/blob/dadebdb1bfabbe6f6d24b0715063d11792c7d6d6/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L5095) records the seven open suppliers. The finite arithmetic formulas and the proof of (1)–(2) above carry B-Tier status.

Remaining WX endpoints: 7
