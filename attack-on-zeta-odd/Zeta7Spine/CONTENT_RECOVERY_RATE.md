# Exact primitive realization and content recovery for the retained zeta-seven determinant

Date: 2026-12-06. Target: B-Tier paper derivation.

Inspected project revision: `b99a5609705b29ed1a51ceeec735892ad420c31e`.

This note proves a finite construction of the actual primitive integer
polynomial and quantifies the rate of determinant-content recovery that a
cofinal small-prime budget would require. The cofinal budget itself remains
open. The construction below preserves the normalization used by the
retained determinant family.

## 1. Retained finite arithmetic data

Use the positive integer sets and multiplicity from the original selector:

\[
\beta=\frac3{40},\qquad
q_K=\prod_{11<p\le\lfloor\sqrt{\log K}\rfloor}p,
\]

\[
A_K=\{a:1\le a\le\beta K,\ q_K\mid a\},\qquad
J_K=\{j:\beta K<j\le K,\ \gcd(j,q_K)>1\},
\qquad r_K=6q_K.
\]

Write \(h=|J_K|\), and restrict to the sufficiently large indices with
\(h>0\). Put

\[
W(t)=\prod_{a\in A_K}(t+a^2)^{r_K},\qquad
D(t)=\prod_{j\in J_K}(t+j^2).
\]

The rational moment functional is

\[
\mu_X(t^e)=(-1)^eB_{2e+2}
\frac{(2e+7)!}{720(2e+2)!},
\]

\[
\mu_X((t+j^2)^{-1})
=j^6(X-H_j^{(7)})+\frac1{2j}-\frac16,
\qquad H_j^{(7)}=\sum_{n=1}^j n^{-7}.
\]

Define the affine rational Hankel matrix and its determinant by

\[
\mathcal G_K(X)_{i,l}
=\mu_X\!\left(\frac{W(t)t^{i+l}}{D(t)}\right),
\qquad 0\le i,l<h,
\qquad \Delta_K(X)=\det\mathcal G_K(X).
\]

The retained leading-coefficient identity is

\[
\Lambda_K:=|\operatorname{lc}\Delta_K|
=\prod_{j\in J_K}j^6
  \prod_{a\in A_K,j\in J_K}(j^2-a^2)^{r_K}>0.
\tag{1}
\]

Thus \(\deg\Delta_K=h\le K\). These definitions, the leading coefficient,
and the algebraic moment realization are retained in
[the current arithmetic-attempt note][arithmetic], Sections I.1 and I.5.
The cumulative local report
`/workspace/scratch/dac653902f9a/MMSM-Zeta7-Normalized-Gaussian-Bridge.md`,
Section 37.C, records the same family.

### A finite rational recipe for every matrix entry

For \(0\le n\le2h-2\), perform monic polynomial division over the rationals:

\[
W(t)t^n=P_n(t)D(t)+R_n(t),\qquad \deg R_n<h.
\]

Let \(z_j=-j^2\) and

\[
u_{n,j}=\frac{W(z_j)z_j^n}{D'(z_j)}\in\mathbb Q.
\]

All denominators \(D'(z_j)\) are nonzero. The unique simple partial-fraction
decomposition gives

\[
\mathcal G_K(X)_{i,l}=\alpha_{i+l}X+\beta_{i+l},
\]

\[
\alpha_n=\sum_{j\in J_K}u_{n,j}j^6,
\]

\[
\beta_n=
\sum_e [t^e]P_n\,(-1)^eB_{2e+2}
       \frac{(2e+7)!}{720(2e+2)!}
+\sum_{j\in J_K}u_{n,j}
       \left(-j^6H_j^{(7)}+\frac1{2j}-\frac16\right).
\tag{2}
\]

Every sum is finite. Bernoulli numbers and harmonic sums are rational,
so this recipe constructs the actual affine matrix using finite rational
arithmetic. No zeta value is needed to construct its coefficients.

## 2. Canonical primitive integer normalization

Choose a positive integer \(s_K\) clearing the coefficients of every affine
entry in (2). For example, take the least common multiple of their positive
reduced denominators. Then

\[
\mathcal A_K(X):=s_K\mathcal G_K(X)\in M_h(\mathbb Z[X]),
\]

\[
H_K(X):=\det\mathcal A_K(X)
=s_K^h\Delta_K(X)\in\mathbb Z[X].
\tag{3}
\]

Let \(g_K>0\) be the greatest common divisor of the coefficients of the
nonzero polynomial \(H_K\), and set

\[
Q_K=H_K/g_K\in\mathbb Z[X],\qquad
a_K=|\operatorname{lc}H_K|,\qquad
\mathscr D_K=a_K/g_K=|\operatorname{lc}Q_K|\in\mathbb N_{>0}.
\tag{4}
\]

Here \(g_K\mid a_K\). The polynomial \(Q_K\) is primitive by construction,
has degree \(h\), and satisfies exactly

\[
\boxed{
Q_K=\mathscr D_K F_K,
\qquad F_K=\Delta_K/|\operatorname{lc}\Delta_K|.
}
\tag{5}
\]

Indeed, \(a_K=s_K^h\Lambda_K\), so both sides of (5) equal
\(s_K^h\Delta_K/g_K\). The use of a positive clearing integer, positive
content, and the absolute leading coefficient preserves the sign of the
polynomial at the target. In particular, the retained positive Gram
realization \(\Delta_K(\zeta(7))>0\) gives \(Q_K(\zeta(7))>0\).

### Least-denominator theorem

The integer \(\mathscr D_K\) is the least positive coefficient denominator
of \(F_K\); more strongly, it divides every integer clearing those
coefficients.

To prove this, write \(F_K=Q_K/\mathscr D_K\). If a positive integer \(m\)
satisfies \(mF_K\in\mathbb Z[X]\), then
\(\mathscr D_K\mid m[X^i]Q_K\) for every coefficient. Since the coefficients
of \(Q_K\) have gcd one, their finite integer Bezout combination is one.
It follows that \(\mathscr D_K\mid m\). Conversely, (5) shows that
\(\mathscr D_K\) clears all coefficients.

This normalization is independent of the chosen clearing integer. For
two choices, pass to a common positive multiple. Multiplication of an
integer polynomial by a positive integer multiplies its positive content
by that same integer, so the resulting primitive polynomial is unchanged.

### Exact agreement with the project's Gauss exponents

For every prime \(p\), let \(\gamma_p\) denote minimum coefficient valuation.
Equations (3)--(4) give

\[
\gamma_p(\Delta_K)=v_p(g_K)-h\,v_p(s_K),
\qquad
v_p(\operatorname{lc}\Delta_K)=v_p(a_K)-h\,v_p(s_K).
\]

Therefore

\[
\boxed{
c_K(p)=v_p(\operatorname{lc}\Delta_K)-\gamma_p(\Delta_K)
=v_p(a_K)-v_p(g_K)=v_p(\mathscr D_K).
}
\tag{6}
\]

Thus \(\mathscr D_K\) is exactly the original \(L_K\), and (4) constructs
the original primitive \(Q_K\). Artificial denominators introduced by
\(s_K\) cancel in (6). The signed quantity \(\gamma_p(\Delta_K)\) is not
assumed nonnegative.

## 3. Finite integer extraction of the relevant prime parts

For a finite set of primes \(S\), put

\[
\operatorname{part}_S(n)=\prod_{p\in S}p^{v_p(n)}
\qquad(n\in\mathbb N_{>0}).
\]

Since \(g_K\mid a_K\), (6) gives the exact integer quotient

\[
\boxed{
\operatorname{part}_S(\mathscr D_K)
=\operatorname{part}_S(a_K)/\operatorname{part}_S(g_K).
}
\tag{7}
\]

This can be extracted without factoring \(a_K\) or \(g_K\). Let
\(P_S=\prod_{p\in S}p\), and choose a natural \(u\) with \(2^u\ge a_K\).
Every prime valuation of \(a_K\), and hence of \(g_K\), is at most \(u\).
Consequently

\[
\operatorname{part}_S(\mathscr D_K)
=\frac{\gcd(a_K,P_S^u)}{\gcd(g_K,P_S^u)}.
\tag{8}
\]

For the filter set, \(P_S=q_K\). For the small-prime set
\(S=\{p:p\le K/5\}\), the exact square budget is equivalently

\[
\boxed{
\gcd(a_K,P_S^u)^2
\le 2^{K^2}\gcd(g_K,P_S^u)^2.
}
\tag{9}
\]

This is a finite integer certificate for the actual determinant. It
retains the gcd of the coefficients after the determinant is formed, so
the signed cancellations between determinant terms remain part of the
calculation. Replacing it by separately labelled pole coefficients would
not establish the same content.

## 4. Raw filter growth and relative content

The current arithmetic note proves, for the original selector,

\[
R_K:=\sum_{p\mid q_K}v_p(\operatorname{lc}\Delta_K)\log p
=\alpha K^2\log\log K+O(K^2),
\qquad \alpha=\frac{333}{800}.
\tag{10}
\]

This is the raw cost before content subtraction; see
[the pinned arithmetic-attempt note][arithmetic], Sections I.2--I.4.

Define the signed aggregate content and its relative value by

\[
\Gamma_K=\sum_{p\mid q_K}\gamma_p(\Delta_K)\log p,
\qquad \eta_K=\Gamma_K/R_K.
\tag{11}
\]

These definitions are used only for sufficiently large \(K\), when
\(R_K>0\) and \(\ell_K:=\log\log K>0\). Since minimum coefficient valuation
is at most leading-coefficient valuation, (6) implies

\[
\Gamma_K\le R_K,\qquad \eta_K\le1,\qquad 1-\eta_K\ge0.
\tag{12}
\]

The value \(\eta_K\) can be negative. It is not a probability.
The exact filter denominator cost is

\[
\boxed{
C_K^{\rm filter}
:=\sum_{p\mid q_K}c_K(p)\log p
=R_K-\Gamma_K=R_K(1-\eta_K).
}
\tag{13}
\]

Equivalently it is the logarithm of the filter-part integer quotient in
(8). Thus the relative-content formulation uses the same finite
normalization as the integer certificate.

## 5. The rate identity and its hypotheses

Retain

\[
Z_K=\frac{K}{q_K(\log K)^2},\qquad
M_K=\sum_{Z_K<p\le K/5}c_K(p)\log p,
\]

\[
C_K^{\rm small}=\log L_{\rm small}(K)
=\sum_{p\le K/5}c_K(p)\log p.
\]

The [proved nonfilter estimate][nonfilter] gives

\[
C_K^{\rm small}=R_K(1-\eta_K)+M_K+E_K,
\qquad 0\le E_K\le\frac{100K^2}{\log K}
\tag{14}
\]

eventually. All filter primes lie below \(Z_K\) at these indices. The
moving range contains only nonfilter primes and satisfies \(p^2>2K\).

There are constants \(C,K_0\) such that, for \(K\ge K_0\),

\[
\boxed{
\left|\frac{C_K^{\rm small}}{K^2}
-\alpha\ell_K(1-\eta_K)-\frac{M_K}{K^2}\right|
\le C(1-\eta_K)+\frac{100}{\log K}.
}
\tag{15}
\]

This follows by substituting (10) into (14) and using (12).
In particular, on any unbounded sequence of indices on which
\(\ell_K(1-\eta_K)\) is bounded,

\[
\boxed{
\frac{C_K^{\rm small}}{K^2}
=\frac{333}{800}\ell_K(1-\eta_K)
+\frac{M_K}{K^2}+o(1).
}
\tag{16}
\]

The boundedness qualification is essential to this absolute \(o(1)\)
statement. It is automatic on every sequence on which
\(C_K^{\rm small}/K^2\) is bounded: by (10), eventually
\(R_K/K^2\ge(\alpha/2)\ell_K\), while all three terms in (14) are
nonnegative. Hence

\[
\ell_K(1-\eta_K)
\le\frac{2}{\alpha}\frac{C_K^{\rm small}}{K^2}.
\]

Every such sequence therefore satisfies

\[
\boxed{\eta_K=1-O(1/\log\log K).}
\tag{17}
\]

The weaker statement \(\eta_K\to1\) would not suffice. For example, a
relative defect \(1-\eta_K=1/\sqrt{\ell_K}\) tends to zero but would give
filter cost asymptotic to \(\alpha K^2\sqrt{\ell_K}\). This illustrates a
rate distinction; it is not an assertion about the actual determinant.

### A precise liminf formulation

Let

\[
T_K=\alpha\ell_K(1-\eta_K)+M_K/K^2\ge0.
\]

Equation (10) gives \(R_K/(\alpha K^2\ell_K)=1+O(1/\ell_K)\).
Using nonnegativity in (14), there is \(\varepsilon_K\to0\) such that

\[
(1-\varepsilon_K)T_K
\le C_K^{\rm small}/K^2
\le(1+\varepsilon_K)T_K+100/\log K.
\]

It follows that the extended liminfs agree:

\[
\boxed{
\liminf_K C_K^{\rm small}/K^2
=\liminf_K\left[
\frac{333}{800}\ell_K(1-\eta_K)+M_K/K^2\right].
}
\tag{18}
\]

When the liminf is finite, this follows by taking bounded subsequences
approaching it; when it is infinite, the two-sided comparison proves the
same conclusion. No global boundedness of the relative defect is asserted.

## 6. Exact thresholds and cofinal requirements

The [current energy and large-prime estimates][energy] leave the sufficient
strict allowance

\[
A_0=\frac{25493}{72000}.
\]

By (18), an independently sufficient arithmetic theorem would produce a
fixed \(\delta>0\) and arbitrarily large common indices satisfying

\[
\frac{333}{800}\ell_K(1-\eta_K)+\frac{M_K}{K^2}
\le A_0-\delta.
\tag{19}
\]

One convenient stronger form is to prove, on one common unbounded set of
indices, upper limits \(u,v\ge0\) for the two terms
\(\ell_K(1-\eta_K)\) and \(M_K/K^2\), with

\[
\frac{333}{800}u+v<\frac{25493}{72000}.
\tag{20}
\]

Separate liminf bounds on unrelated subsequences cannot be added.

If the moving contribution were proved to be \(o(K^2)\) on that same set,
the corresponding filter-only strict threshold would be

\[
\frac{A_0}{\alpha}
=\frac{25493/72000}{333/800}
=\boxed{\frac{25493}{29970}}.
\tag{21}
\]

Without such a moving-range estimate, (21) is only the ceiling obtained
by discarding a nonnegative cost; it does not allocate that cost for free.

### The stronger integer square budget

At a supplied index satisfying \(L_{\rm small}(K)^2\le2^{K^2}\),

\[
\frac{C_K^{\rm small}}{K^2}\le\frac{\log2}{2}
\le\frac{1123}{3240}.
\]

Along any unbounded sequence of such indices, (16) therefore implies

\[
\limsup\left[
\frac{333}{800}\ell_K(1-\eta_K)+M_K/K^2\right]
\le\frac{\log2}{2}.
\tag{22}
\]

In particular the necessary filter-only upper allowance is

\[
\limsup\ell_K(1-\eta_K)
\le\frac{400}{333}\log2
\le\frac{1123/3240}{333/800}
=\boxed{\frac{22460}{26973}}.
\tag{23}
\]

The final rational number is an upper bound on the exact square threshold.
A strict rate bound below that rational number alone does not force the
integer square inequality.

For a sufficient square-budget supply, use a strict common-subsequence
bound in (20) with right side \((\log2)/2\). A rational sufficient
alternative follows from the already proved lower bound
\(\log2\ge842/1215\):

\[
\frac{333}{800}u+v<\frac{421}{1215}
\quad\Longrightarrow\quad
L_{\rm small}(K)^2\le2^{K^2}
\text{ eventually on that unbounded set}.
\tag{24}
\]

If \(v=0\), its filter-only sufficient threshold is

\[
\frac{421/1215}{333/800}
=\boxed{\frac{67360}{80919}}.
\tag{25}
\]

The strict slack absorbs the error in (16). Equations (22)--(25) keep the
directions of the upper and lower bounds on \(\log2\) distinct.

## 7. A further necessary uniformity consequence

Content recovery at a fixed finite set of filter primes cannot suffice
for a bounded normalized filter cost if all other filter primes have
nonpositive Gauss content. For a fixed finite set \(S\), the uniform raw
valuation estimate in [the arithmetic note][arithmetic] gives

\[
\sum_{p\in S}v_p(\operatorname{lc}\Delta_K)\log p=O(K^2).
\]

Since \(\gamma_p(\Delta_K)\le v_p(\operatorname{lc}\Delta_K)\), positive
content confined to \(S\) would give a constant \(C_S\) such that
\(\Gamma_K\le C_S K^2\) eventually. This is only an upper bound;
\(\Gamma_K\) may be negative. Equations (10) and (13) would then force

\[
C_K^{\rm filter}/K^2\ge\alpha\log\log K-O(1)\longrightarrow\infty.
\]

Thus a successful cofinal sequence needs a content theorem reaching a
growing collection of filter primes. This is a restriction on the scope
of a proposed proof, not a proof that the actual cofinal budget fails.

## 8. What has and has not advanced

Equations (2)--(9) provide a canonical finite rational/integer construction
of the actual family and its exact small-prime certificate. Equations
(15)--(25) identify the required recovery rate, with explicit subsequence
and boundedness conditions. They connect the new raw filter divergence to
the previously proved nonfilter reduction.

No estimate establishing (19), (20), or (24) for the actual family is
proved here. Prime-counting information and a fixed probability measure
do not by themselves establish these determinant-content estimates.
The remaining provider must control the coefficient gcd after the actual
signed determinant has been formed, together with the moving prime range.

This note contains paper derivations and static source inspection only.
It adds no Lean theorem, compiler result, research axiom, or claimed
cofinal witness supply. No numerical experiment was performed.

## Pinned sources

- `Irrationality-snipa/ZETA7_COFINALITY_ARITHMETIC_ATTEMPT_20261206.md`:
  original selector, uniform raw filter valuations, the coefficient
  \(333/800\), and exact polynomial/simple-pole moment realization.
- `Irrationality-snipa/ZETA7_NONFILTER_COST_AND_POLE_RENORMALIZATION.txt`:
  the uniform nonfilter estimate, moving-range reduction, and distinction
  between Gauss content and raw leading coefficient.
- `Irrationality-snipa/ZETA7_SQUARE_BUDGET_AND_HIGHER_PADIC_CONTENT.txt`:
  the allowance \(25493/72000\), integer square-budget receiver, and both
  rational bounds on \(\log2\) used above.

[arithmetic]: https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_COFINALITY_ARITHMETIC_ATTEMPT_20261206.md
[nonfilter]: https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_NONFILTER_COST_AND_POLE_RENORMALIZATION.txt
[energy]: https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_SQUARE_BUDGET_AND_HIGHER_PADIC_CONTENT.txt
