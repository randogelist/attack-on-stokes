# PAHVRPNT · Recovery from arbitrary late even shifts

*19 December 2026 · Research notes on the P-functional and AHVRPNT*

**Arbitrary shifts** · [Multiplicity](PAHVRPNT_Multiplicity.md) · [Subexponential growth](PAHVRPNT_Subexponential_Growth.md) · [RH-type admission](PAHVRPNT_RH_Admission.md)

**Result.** Fix a nonempty finite set of $d$ odd-zeta derivative coordinates. Once the first shift is sufficiently large, **every** choice of $d$ distinct positive even shifts determines the entire gradient. The gaps may grow without bound. The same threshold works for all arithmetic cutoffs containing the last independent coefficient row. The error from using the cutoff inverse on the full moments decreases geometrically with the first shift, even when the gaps are large.

Sections 1–5 give an on-paper argument. Section 6 records exactly what the native worker checked. The estimates address recovery of the gradient. Proving cancellation for numerical relations remains open.

## 1. Arithmetic setting

For $I\subset\mathbb N_0^2$, $0<|I|=d<\infty$, put

$$
Z_{k,m}=\zeta^{(m)}(2k+3),\qquad
 g_{k,m}=(\partial_{k,m}P)(Z),\qquad
 a_n(k,m)=\Lambda(n)n^{-2k-3}(-\log n)^m .
$$

We allow any column $g\in\mathbb C^d$, including the gradient of a rational polynomial. Write $M_g(s)=\sum_{n\ge2}n^{-s}a_ng$. For $1\le r_1<\cdots<r_d$ integers, define

$$
(K_N)_{i,\bullet}=\sum_{2\le n\le N}n^{-2r_i}a_n,\qquad
 (K_\infty g)_i=M_g(2r_i).
$$

Here $N$ is inclusive. This agrees with the Lean cutoff over $0\le n'<N$ after $n=n'+1$. Since $\Lambda(n)\le\log n$, we have $\sum_n\|a_n\|_2<\infty$.

Let $n_j$ be the first integer for which the coefficient rows through that integer have rank $j$. The $n_j$ are prime powers. They exist because a vector killed by every prime row must be zero. Indeed, for a nonzero vector take the smallest active $k$ and then the largest active $m$ at that $k$. Divide $a_p g$ by $(\log p)p^{-2k-3}(-\log p)^m$. The quotient tends to the corresponding nonzero coordinate along unbounded primes. This uses only infinitude of the primes.

Set $A=(a_{n_j})_{j=1}^d$, $B=A^{-1}$, $b_j=B_{\bullet,j}$, and $x_j=n_j^{-2}$. Then $x_1>\cdots>x_d>0$. The choice of the first independent rows ensures

$$
a_n b_j=0\quad(n<n_j),\qquad a_{n_j}b_j=1.
$$

If $N<n_d$, every row of $K_N$ belongs to a space of dimension below $d$. Thus $n_d$ is the smallest possible inclusive cutoff for full linear recovery.

## 2. A determinant estimate uniform in the gaps

For $y_1>\cdots>y_h>0$ and integers $0\le s_1<\cdots<s_h$ let

$$
L=\prod_{j=1}^h y_j^{s_{h+1-j}},\qquad
 \Delta(y)=\prod_{a<b}(1-y_b/y_a).
$$

Then

$$
\Delta(y)L\ \le\ \big|\det(y_j^{s_i})_{i,j=1}^h\big|\ \le\ h!L. \tag{1}
$$

The upper bound follows by pairing the largest exponent with the largest node in the permutation expansion.

For the lower bound, induct on $h$ and prove simultaneously that the sign is $(-1)^{h(h-1)/2}$. The case $h=1$ is immediate. Working from row $h$ down to 2, replace row $i$ by row $i$ minus $y_h^{s_i-s_{i-1}}$ times row $i-1$. Expand along the last column. After factoring out $y_h^{s_1}$ and $\prod_{j<h}(y_j-y_h)$, the remaining entries are

$$
\sum_{\ell=s_{i-1}}^{s_i-1} y_j^\ell y_h^{s_i-1-\ell}
 \quad (2\le i\le h,\ j<h).
$$

The exponent intervals in successive rows are disjoint and ordered. By multilinearity and induction all resulting determinants have the same sign. The cofactor sign gives the asserted sign in dimension $h$. Keep just the term $\ell=s_i-1$ in each row. Applying the inductive lower bound gives

$$
y_h^{s_1}\prod_{j<h}(y_j-y_h)\,
 \Delta(y_1,\ldots,y_{h-1})\prod_{j<h}y_j^{s_{h+1-j}-1}
 =\Delta(y)L.
$$

No bound on any gap $s_{i+1}-s_i$ occurs.

## 3. Uniform recovery and the singular values

Write $F_N=K_N B$. For $N\ge n_d$, including $N=\infty$, the pivot identities give

$$
(F_N)_{ij}=x_j^{r_i}(1+e_{ij}),\qquad
 |e_{ij}|\le C\theta^{r_1},\qquad
 C=\max_j\sum_{n>n_j}|a_nb_j|,\qquad
 \theta=\left(\frac{n_d}{n_d+1}\right)^2<1.
$$

Indeed each remainder has factors $(n_j/n)^{2r_i}$. A finite upper bound for $C$ is
$\max_j\sum_{(k,m)\in I}|(b_j)_{k,m}|(m+1)!$, using
$(\log n)^{m+1}\le(m+1)!\,n$ and $\sum_{n\ge2}n^{-2}\le1$.

Put $\Delta_h=\prod_{a<b\le h}(1-x_b/x_a)$ and $L_h=\prod_{j=1}^h x_j^{r_{h+1-j}}$, with $L_0=1$. Choose $R\ge1$ so that, for $u=C\theta^R$,

$$
h!\big((1+u)^h-1\big)\le\tfrac12\Delta_h
 \qquad(1\le h\le d). \tag{2}
$$

Such an $R$ exists and depends only on $I$. It is a sufficient bound once the pivot data are known.

For $r_1\ge R$, the determinant of the initial $h$-by-$h$ submatrix changes from the unperturbed alternant by at most $h!((1+u)^h-1)L_h$. This follows by expanding each product of $h$ perturbed entries and bounding the unperturbed products by $L_h$. Equations (1) and (2) give an absolute lower bound $\Delta_h L_h/2$. Every $h$-row, $h$-column minor has magnitude at most $h!(1+u)^h L_h$, since the first $h$ nodes are the largest and the first $h$ exponents the smallest, with $0<x_j<1$.

In particular $K_N$ is invertible. For the decreasing singular values $\sigma_1\ge\cdots\ge\sigma_d$, we obtain the stronger estimate

$$
\boxed{\displaystyle
 \sigma_h(K_N)\asymp_I \frac{L_h}{L_{h-1}}
   =\prod_{i=1}^{h}n_{h+1-i}^{-2(r_i-r_{i-1})},
 \qquad r_0=0.} \tag{3}
$$

Here $\asymp_I$ means two positive comparison constants depending only on $I$, uniform in all shifts and cutoffs under consideration. To prove (3), the matrix of the $h$-th exterior power consists of the $h$-minors. Its operator norm lies between the largest absolute minor and $\binom dh$ times that maximum. By singular value decomposition this norm is the product of the first $h$ singular values. Multiplication by the fixed invertible $B$ changes that norm only by constants depending on $I$. Divide the product estimates at $h$ and $h-1$.

For consecutive exponents $r_i=r+i-1$, this reduces to $\sigma_h(K_N)\asymp_I n_h^{-2r}$. With arbitrary gaps, (3) describes the additional loss in precision. The count $d$ is optimal for complex-linear recovery on all of $\mathbb C^d$ by dimension.

## 4. Using a finite inverse on the full samples

A direct norm estimate using $\|K_N^{-1}\|$ can be very poor when $r_d$ is large. The omitted arithmetic terms have extra structure. For any finite $N\ge n_d$ and $r_1\ge R$,

$$
\boxed{\displaystyle
 \|K_N^{-1}K_\infty-\mathrm{Id}\|_2
 \le C_I\left(\frac{n_d}{N+1}\right)^{2r_1}.} \tag{4}
$$

Thus the arithmetic truncation error after inversion is controlled by the **first** shift uniformly in the later gaps.

To prove this, put $E=F_\infty-F_N$, $z=(N+1)^{-2}<x_d$. Then $|E_{ij}|\le C z^{r_i}$. Cramer's rule for an entry of $F_N^{-1}E$ replaces one column $j$ of $F_N$ by a column of $E$. In any permutation term, if the replacement occurs in row $i$, its node factor satisfies

$$
z^{r_i}\le x_j^{r_i}(z/x_d)^{r_1}.
$$

After restoring $x_j^{r_i}$, the product of node powers over all $d$ columns is bounded by $L_d$. The numerator is at most $d!C(1+u)^{d-1} L_d(z/x_d)^{r_1}$. The denominator is at least $\Delta_d L_d/2$. Since $K_N^{-1}K_\infty-\mathrm{Id}=B F_N^{-1}E B^{-1}$, a valid constant is

$$
C_I=\frac{2d\,d!\, C(1+u)^{d-1}}{\Delta_d}\|B\|_2\|B^{-1}\|_2.
$$

For external sample error $\eta$, the estimate becomes

$$
\|K_N^{-1}(K_\infty g+\eta)-g\|_2
 \le C_I\left(\frac{n_d}{N+1}\right)^{2r_1}\|g\|_2+
       C'_I\frac{L_{d-1}}{L_d}\|\eta\|_2.
$$

This distinction matters for the compact spectral window. The arithmetic bound (4) uses the precise form of the omitted Dirichlet terms. A compact zero-window error needs its own estimate before inversion. No window radius uniform over unbounded shifts is claimed.

**Example.** For $I=\{(0,0),(1,0)\}$, the gradient coordinates correspond to the values at 3 and 5. The first pivots are 2 and 3 because the coordinate ratios $1/4$ and $1/9$ differ. For $a<b$ with $a$ large,

$$
\sigma_2(K_N)\asymp_I 3^{-2a}2^{-2(b-a)},\qquad
 \|K_3^{-1}K_\infty-\mathrm{Id}\|_2\le C_I(3/4)^{2a}.
$$

The full arithmetic sum and the cutoff at 3 use the same gradient. Widely spaced shifts amplify arbitrary external errors even though the arithmetic tail after inversion remains small.

## 5. Consequence for numerical relations

Here OZDI means algebraic independence over $\mathbb Q$ of the family of all odd-zeta jets.

For the arithmetic response of a single $P$, any $d$ distinct zeros $M_g(2r_i)=0$ with $r_1\ge R(I)$ force $g=0$. Hence a nonzero gradient permits at most $d-1$ distinct zeros in that entire tail. This is uniform in $P$ at fixed support.

If every rational polynomial relation on the numerical jets has such a block, algebraic independence follows. Otherwise choose a nonzero relation of least total degree. An occurring variable has a nonzero formal partial of smaller degree in characteristic zero. That partial cannot vanish at the jets, contradicting gradient recovery. The converse follows because under independence only the zero polynomial is a relation.

**How this compares with the diagonal tolerance.** For $g\ne0$ the first $q$ with $a_qg\ne0$ exists and satisfies $q\le n_d$. Absolute summability gives $q^{2r}M_g(2r)\to a_qg\ne0$ by dominated convergence. Hence the bound $|M_g(2r)|\le(r+1)^{-2r}$ cannot occur infinitely often, since $(q/(r+1))^{2r}\to0$. For $g=0$ it always holds. This scalar proof uses no matrix inversion. The finite recovery argument gives the additional information of how many exact zeros are possible and how stable inversion is.

There is still no proof that a numerical relation supplies the required zeros. For example, if $\zeta(5)$ were algebraic with minimal polynomial $P$, then $P'(\zeta(5))\ne0$ and

$$
M_g(2r)=P'(\zeta(5))\sum_{n\ge2}\Lambda(n)n^{-5-2r}\ne0
 \quad\text{for every }r\ge0.
$$

Thus even this one-variable instance of the proposed admission would establish transcendence of $\zeta(5)$.

## 6. Source and verification boundary

The arithmetic argument above uses absolute summability, coefficient separation and finite linear algebra. It extends the consecutive-shift argument in [DAI §57](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L4593-L4678) to arbitrary gaps. The [spectral interpretation](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/secondgen/PreLean/Spine/Admission/PAHVRSpectral.lean#L28-L53) additionally invokes the principal AHVR witness.

| Evidence | Scope |
|---|---|
| [DAI §§57–59](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/DAI/PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L4593-L4859) | Earlier paper arguments for consecutive late shifts, completion of the derivative blocks and the first surviving coefficient. |
| [DAI §§64–65](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/DAI/PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L5463-L5650) | The paper argument with one shift uses the whole ideal of rational relations. A single scalar cannot identify an arbitrary gradient in dimension above one. |
| [PAHVRPNT.lean](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/secondgen/PreLean/Spine/Admission/PAHVRPNT.lean#L136-L269) | Finite transfer for selected shifts, a support-dependent threshold, recurrence, small subsequences and the diagonal tolerance $(r+1)^{-2r}$. |
| [Native worker receipt](https://github.com/randogelist/test/actions/runs/50413272565/job/155544903129) | Source 69bc57e6bd, package secondgen, target +PreLean.Spine.Admission.PAHVRPNT:leanArts, worker leaner-e-01, attempt 1, build finished with exit 0. |

This receipt covers the cited module at its recorded revision. The arbitrary-gap proof, singular-value estimates and truncated inverse bound in this note have no Lean verification. No change to a project register or evidence classification is made.

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [Taylor tests and Lean evidence](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L526)
