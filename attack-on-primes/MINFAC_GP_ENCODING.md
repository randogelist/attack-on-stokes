# ANALYTIC MINFAC GP ENCODING

Branch: `main`  
Target: B-Tier analytical identity with prepared Lean closure  
Package: `attack-on-primes`  
Provider observation: `randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`

This construction is universal in the integer `N`. It does not select a
Mersenne number, a record prime, a progression candidate, or any other
arithmetic example.

## 1. Divisor spectrum and ground state

For every integer `N > 1`, define the finite nonempty spectrum

\[
\Sigma_N
=
\{q\in\mathbb N:2\le q\le N,\ q\mid N\}.
\]

Its ground state is

\[
m_N:=\min \Sigma_N.
\]

By the defining minimality property of `Nat.minFac`,

\[
\boxed{m_N=\operatorname{minFac}(N).}
\]

Equivalently, for every `q`,

\[
q=\operatorname{minFac}(N)
\iff
q\in\Sigma_N
\ \wedge\
\forall r\in\Sigma_N,\ q\le r.
\]

This is the discrete spectral input. The GP layer below is analytical rather
than an enumeration or first-hit machine.

## 2. Exponential feature map and GP kernel

For `s\in\mathbb R` and `q\in\Sigma_N`, define

\[
\phi_s(q)=e^{-sq}.
\]

The divisor GP covariance kernel is

\[
K_N(s,t)
=
\sum_{q\in\Sigma_N}\phi_s(q)\phi_t(q)
=
\sum_{q\in\Sigma_N}e^{-(s+t)q}.
\]

It is positive semidefinite. For every finite family of real coefficients
`c_i` and parameters `s_i`,

\[
\begin{aligned}
\sum_{i,j}c_ic_jK_N(s_i,s_j)
&=
\sum_{q\in\Sigma_N}
\left(\sum_i c_i e^{-s_iq}\right)^2\\
&\ge0.
\end{aligned}
\]

Consequently `K_N` is the covariance kernel of a centered finite-dimensional
Gaussian process. One explicit realization is

\[
X_N(s)=\sum_{q\in\Sigma_N}\xi_qe^{-sq},
\]

where the `\xi_q` are independent standard real Gaussian variables.

No probabilistic existence theorem is needed for the arithmetic identity: the
finite feature-factorization already contains all required positivity.

## 3. Variance as a divisor partition function

The GP variance is

\[
V_N(s)
:=K_N(s,s)
=
\sum_{q\in\Sigma_N}e^{-2sq}.
\]

Let

\[
m=m_N=\operatorname{minFac}(N),
\qquad
D_N=|\Sigma_N|.
\]

Factoring out the unique ground-state term gives

\[
V_N(s)
=e^{-2sm}\bigl(1+R_N(s)\bigr),
\]

where

\[
R_N(s)
=
\sum_{\substack{q\in\Sigma_N\\q>m}}
e^{-2s(q-m)}.
\]

Because distinct integer spectral points satisfy `q-m\ge1`, for `s\ge0`,

\[
0\le R_N(s)\le(D_N-1)e^{-2s}.
\]

Therefore

\[
\boxed{
\lim_{s\to\infty}
e^{2s\operatorname{minFac}(N)}V_N(s)=1.
}
\]

The Lean source proves this by writing the normalized variance as the finite
sum

\[
\sum_{q\in\Sigma_N}e^{-2s(q-m)}
\]

and proving termwise convergence to the indicator of the unique ground state.

## 4. Free-energy recovery of `minFac`

Define the zero-temperature free energy

\[
F_N(s)
:=-\frac{1}{2s}\log V_N(s),
\qquad s>0.
\]

Using the normalized variance

\[
\widetilde V_N(s)=e^{2sm}V_N(s),
\]

one has the exact identity

\[
F_N(s)
=
m-
\frac{\log \widetilde V_N(s)}{2s},
\qquad s\ne0.
\]

The source proves

\[
\widetilde V_N(s)\longrightarrow1,
\qquad
\log\widetilde V_N(s)\longrightarrow0,
\qquad
\frac{\log\widetilde V_N(s)}{2s}\longrightarrow0.
\]

Consequently,

\[
\boxed{
\operatorname{minFac}(N)
=
-\lim_{s\to\infty}
\frac{1}{2s}\log K_N(s,s).
}
\]

Equivalently,

\[
\boxed{
\operatorname{minFac}(N)
=
-\lim_{s\to\infty}
\frac{1}{2s}
\log
\left(
\sum_{\substack{q\mid N\\q\ge2}}
e^{-2sq}
\right).}
\]

This is a finite-spectrum Laplace principle: `minFac` is the ground-state
energy selected by the low-temperature limit.

## 5. Quantitative B-Tier estimate and finite-parameter rounding

The sharper B-Tier factorization gives

\[
0\le R_N(s)\le(D_N-1)e^{-2s}
\]

and hence

\[
\boxed{
m-rac{\log D_N}{2s}
\le F_N(s)\le m.}
\]

Since `D_N\le N`,

\[
m-rac{\log N}{2s}
\le F_N(s)\le m.
\]

For every `s>\log N`, this implies

\[
m-\frac12<F_N(s)\le m,
\]

so the integer is exactly recovered by rounding:

\[
\boxed{
\operatorname{minFac}(N)
=
\left\lceil
-\frac{1}{2s}\log K_N(s,s)
\right\rceil,
\qquad s>\log N.}
\]

The limit closure is represented in Lean source. The explicit cardinality
bound and ceiling identity remain separate quantitative strengthening targets.

## 6. Logarithmic-slope form

Differentiating the finite sum gives

\[
-\frac12\frac{d}{ds}\log V_N(s)
=
\frac{
\sum_{q\in\Sigma_N}q e^{-2sq}
}{
\sum_{q\in\Sigma_N}e^{-2sq}
}.
\]

The right-hand side is the Gibbs expectation of the divisor spectral value.
It converges to the ground state:

\[
\boxed{
\operatorname{minFac}(N)
=
-\frac12
\lim_{s\to\infty}
\frac{d}{ds}\log K_N(s,s).}
\]

Thus the same integer is recovered in three analytical coordinates:

\[
\boxed{
\text{ground spectral point}
\iff
\text{free-energy limit}
\iff
\text{logarithmic-slope limit}.}
\]

The logarithmic-slope identity is the next independent formal layer; it is not
silently folded into the free-energy theorem.

## 7. Lean source map

Source: [`MinFacGP.lean`](MinFacGP.lean)

Generic arithmetic layer:

- `MinFacGP.DivisorHit`
- `MinFacGP.divisorSupport`
- `MinFacGP.IsGroundState`
- `MinFacGP.MINFAC_EQ_IFF_DIVISOR_GP_GROUND_STATE`

Gram and partition-function layer:

- `MinFacGP.Analytic.feature`
- `MinFacGP.Analytic.kernel`
- `MinFacGP.Analytic.variance`
- `MinFacGP.Analytic.kernel_eq_laplace`
- `MinFacGP.Analytic.kernel_symm`
- `MinFacGP.Analytic.variance_eq_sum_sq`
- `MinFacGP.Analytic.variance_nonneg`
- `MinFacGP.Analytic.variance_eq_laplace`
- `MinFacGP.Analytic.variance_pos`

Normalized spectral layer:

- `MinFacGP.Analytic.normalizedTerm`
- `MinFacGP.Analytic.normalizedVariance_eq_sum`
- `MinFacGP.Analytic.normalizedVariance_pos`
- `MinFacGP.Analytic.tendsto_normalizedTerm`
- `MinFacGP.Analytic.normalizedVariance_tendsto_one`

Free-energy layer:

- `MinFacGP.Analytic.log_normalizedVariance_div_tendsto_zero`
- `MinFacGP.Analytic.freeEnergy_eq_groundState_sub_log_normalized`
- `MinFacGP.Analytic.freeEnergy_tendsto_minFac`
- `MinFacGP.Analytic.FreeEnergyRecoversMinFac`
- `MinFacGP.Analytic.NormalizedVarianceRecoversMinFac`
- `MinFacGP.Analytic.AnalyticMinFacEncoding`
- `MinFacGP.Analytic.ANALYTIC_MINFAC_ENCODING`

The capstone has the universal interface

```lean
MinFacGP.Analytic.ANALYTIC_MINFAC_ENCODING
    {N : ℕ} (hN : 1 < N) :
    MinFacGP.Analytic.AnalyticMinFacEncoding N
```

Static audit surface: [`MinFacGPWorkCheck.lean`](MinFacGPWorkCheck.lean)

## 8. Scope and next obligations

This analytical layer intentionally excludes:

- any chosen integer or record-prime example;
- an admissible arithmetic progression;
- dyadic `(k,t)` coordinates;
- a sequential factor search;
- a killed shift or nilpotency machine;
- a claim of reduced computational complexity.

The next universal analytical obligations are:

1. formalize positive semidefiniteness of `K_N` for arbitrary finite test
   families;
2. formalize the logarithmic derivative and Gibbs-mean identity;
3. prove the Gibbs mean converges to `Nat.minFac N`;
4. formalize the explicit remainder and exact finite-parameter rounding bound.

## 9. Evidence boundary

The universal closure is prepared Lean source on `main`. No local Lean, Lake,
or kernel command was run. No native worker was assigned to this target.
Compilation, theorem-level axiom output, and a native work pass therefore
remain unobserved. Prepared code is not a verified proof, final certification,
or database admission.
