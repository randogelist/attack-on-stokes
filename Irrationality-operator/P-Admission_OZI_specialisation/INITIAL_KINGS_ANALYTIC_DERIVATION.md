# Initial KINGS analytic derivation

Status: B-Tier derivation; unconditional analytic input; Lean proof not yet compiled.

## 1. Definitions

Fix \(L\geq2\) and \(\alpha\in\mathbb R\). For \(\Re s>1\), define
\[
F_{\alpha,L}(s)
=\varphi(L)\sum_{\substack{p\text{ prime}\\p\equiv1\pmod L}}
e^{2\pi i\alpha(p-1)}p^{-s}.
\]
Set
\[
K_{\alpha,L}(s)=e^{F_{\alpha,L}(s)}
\]
and
\[
D_{\alpha,L}(s)
=\varphi(L)\sum_{\substack{p\text{ prime}\\p\equiv1\pmod L}}
(\log p)e^{2\pi i\alpha(p-1)}p^{-s}.
\]

The sums are initially interpreted as ordinary Dirichlet series, with convergence established below.

## 2. Local uniform convergence

Let \(K\) be a compact subset of the half-plane \(\Re s>1\). Choose
\[
1<\sigma_0<\inf_{s\in K}\Re s.
\]
For every prime \(p\),
\[
|e^{2\pi i\alpha(p-1)}p^{-s}|
=p^{-\Re s}\leq p^{-\sigma_0}.
\]
Likewise,
\[
|(\log p)e^{2\pi i\alpha(p-1)}p^{-s}|
\leq (\log p)p^{-\sigma_0}.
\]

The two majorants are summable because
\[
\sum_{p\text{ prime}}p^{-\sigma_0}
\leq\sum_{n\geq2}n^{-\sigma_0}<\infty
\]
and
\[
\sum_{p\text{ prime}}(\log p)p^{-\sigma_0}
\leq\sum_{n\geq2}(\log n)n^{-\sigma_0}<\infty.
\]
The second integer series converges for every \(\sigma_0>1\), for example by the integral test.

The Weierstrass M-test therefore gives local uniform absolute convergence of both the logarithmic series and its termwise derivative series on \(\Re s>1\). Hence \(F_{\alpha,L}\) is holomorphic there, and termwise differentiation is valid.

## 3. Product and logarithmic derivative

Since the complex exponential never vanishes,
\[
K_{\alpha,L}(s)=e^{F_{\alpha,L}(s)}\ne0.
\]
The chain rule gives
\[
K'_{\alpha,L}(s)
=e^{F_{\alpha,L}(s)}F'_{\alpha,L}(s)
=K_{\alpha,L}(s)F'_{\alpha,L}(s).
\]
Termwise differentiation yields
\[
F'_{\alpha,L}(s)
=-\varphi(L)
\sum_{\substack{p\text{ prime}\\p\equiv1\pmod L}}
(\log p)e^{2\pi i\alpha(p-1)}p^{-s}.
\]
Therefore
\[
\boxed{-K'_{\alpha,L}(s)/K_{\alpha,L}(s)=D_{\alpha,L}(s).}
\]

This proves the initial KINGS analytic adapter for every real phase \(\alpha\) and every fixed modulus \(L\geq2\), independently of any KGRH-type hypothesis.

## 4. Consequence for the PreLean package

The \`KINGSInitialAnalyticAdapter\` is a classical theorem to prove, not a conjectural input. It supplies:

- summability of the initial prime series;
- summability of the logarithmically weighted derivative series;
- holomorphy of the initial logarithmic series;
- the exact identity \(-K'/K=D\).

The C₀ continuation witness is now explicitly required to carry this initial analytic certificate. This prevents a \`tsum\` value in the nonsummable fallback case from being treated as the intended prime Dirichlet series.

## 5. Formalization plan

Use a compact-set majorant with a rational or real lower bound \(\sigma_0>1\). Prove the two integer comparison series summable, then apply the locally-uniform-series theorem and its termwise-derivative theorem. Finally use the derivative formula for \`Complex.exp\`.

No prime number theorem, zero-free continuation, Apéry identity, or odd-zeta independence is used in this lemma.

## 6. Evidence boundary

The argument is complete on paper. Its Lean implementation remains uncompiled and must be checked against the exact Lean 4.33.0 / pinned Mathlib API. It does not close C₀ or the remaining WX endpoint.
