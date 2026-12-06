# FRONTDOOR

**Project:** Number-Theory  
**Project branch:** main  
**Name assigned:** 6 December 2026  
**Status:** B-Tier mathematical statement, inherited from Section 6.1 of NUMBER_FRONTIER_General_Theorem.md; naming does not change its verification status.

## Theorem — nested witnessed irrational families of every Hausdorff dimension

For every integer \(b\ge2\), there is an explicitly defined family \((H_{b,s})_{s\in[0,1]}\) such that

\[
H_{b,0}=T_b,\qquad H_{b,1}=H_b,
\]

\[
H_{b,s}\subsetneq H_{b,t}\qquad(0\le s<t\le1),
\]

\[
\alpha_b\in H_{b,s}\subset
\left(\frac1{b+1},\frac1b\right)\setminus\mathbb Q,
\]

\[
|H_{b,s}|=2^{\aleph_0},\qquad \dim_H H_{b,s}=s.
\]

Every \(H_{b,s}\) is compact and perfect. For interior parameters,

\[
0<\mathcal H^s(H_{b,s})<\infty\qquad(0<s<1).
\]

The name **FRONTDOOR** designates this statement, including the interior critical Hausdorff-measure conclusion. NUMBER_FRONTIER_1 retains its earlier name and is recovered by the endpoint families.

## Explicit definitions

Set

\[
q_n=b^{3^{n+1}}+1,\qquad p_0=b^2-b+2,\qquad
r_n=\frac{q_{n+1}}{q_n}\in\mathbb N,
\]

\[
\alpha_b=\sum_{k=0}^{\infty}\frac1{b^{3^k}+1},
\qquad a_s=\frac{2(1-s)}{1+2s}.
\]

For \(j\ge1\), define

\[
w_j(s)=\min\!\left\{
\left\lfloor\frac{r_{j-1}}2\right\rfloor,
\max\!\left\{(j+2)^2,\left\lceil q_{j-1}^{a_s}\right\rceil\right\}
\right\},
\]

\[
M_j(s)=\left\lfloor\frac{r_{j-1}}{w_j(s)}\right\rfloor,
\qquad
H_{b,s}=\left\{
\frac{p_0}{q_0}+\sum_{j=1}^{\infty}\frac{c_j}{q_j}:
c_j\in\{1,\ldots,M_j(s)\}\right\}.
\]

The set \(T_b\) uses the binary digits \(c_j\in\{1,2\}\). The set \(H_b\) uses the full digit bounds \(\lfloor r_{j-1}/(j+2)^2\rfloor\). The common member \(\alpha_b\) has every variable digit equal to one, since

\[
\frac{p_0}{q_0}=\frac1{b+1}+\frac1{b^3+1}.
\]

## Proof and inherited witness

The construction and its proof are Section 6.1 of NUMBER_FRONTIER_General_Theorem.md. Its general digit theorem supplies compactness, perfection, unique coding, the exact Hausdorff dimension formula, and the rational-exclusion witnesses. The specialization proceeds as follows.

At \(s=0\), the upper clipping gives \(w_j(0)=\lfloor r_{j-1}/2\rfloor\), hence \(M_j(0)=2\). At \(s=1\), the weights are \(w_j(1)=(j+2)^2\). These prove the endpoint identities. As \(s\) increases, the weights decrease and the digit alphabets increase. Distinct parameters have strictly different alphabets eventually, so unique coding gives strict nesting.

All weights satisfy \(w_j(s)\ge(j+2)^2\). For a point coded by \((c_j)\), define the integer sequence

\[
p_{n+1}=r_np_n+c_{n+1}.
\]

The same uniform residual bound holds for every parameter:

\[
0<q_nX-p_n\le\frac2{(n+3)^2}\longrightarrow0.
\]

If \(X=A/d\) were rational, multiplication by \(d\) would eventually place the integer \(q_nA-dp_n\) strictly between zero and one. This proves irrationality without changing the witness mechanism. The prefix and tail estimate also give

\[
\frac1{b+1}<X\le
\frac1{b+1}+\frac{11}{9(b^3+1)}<\frac1b.
\]

For \(0<s<1\), the clipping and polynomial cutoff are eventually inactive. With \(N_n(s)=\prod_{j=1}^nM_j(s)\), the summable rounding errors yield

\[
\log N_n(s)=\left(1-\frac{a_s}{2}\right)\log q_n+O(1),
\]

\[
\log\frac{q_{n+1}}{M_{n+1}(s)}=(1+a_s)\log q_n+o(1).
\]

The general dimension formula therefore gives

\[
\dim_HH_{b,s}=\frac{1-a_s/2}{1+a_s}=s.
\]

For the interior parameters, the cylinder diameters satisfy \(d_n(s)\asymp q_n^{-(1+a_s)}\), and \(N_n(s)d_n(s)^s\) is bounded above and below by positive constants. The cylinder cover gives finite \(s\)-dimensional Hausdorff measure; the general theorem's two-scale mass bound gives its positivity. The previously established endpoint dimensions are zero and one.

## Scope

The finite positive critical-measure conclusion is restricted to \(0<s<1\). At \(s=0\), the set is uncountable and its counting measure \(\mathcal H^0\) is infinite; at \(s=1\), \(H_b\) has Lebesgue measure zero.

“Explicitly defined” refers to the displayed formulas for every real parameter \(s\). It does not assert an effective algorithm for an unspecified noncomputable real parameter. For rational \(s\), the digit bounds can be determined by exact integer comparisons.

The existing transcendence refinements and the separate Outsiderclass L1 embedding remain consequences or extensions with their own statements. No native compiler pass or new formal admission is asserted by assigning this name.

## Source

NUMBER_FRONTIER_General_Theorem.md, Sections 4.2, 6, and 6.1.
