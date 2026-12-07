# UNIVERSAL ANALYTIC MINFAC GP ENCODING

Branch: `main`  
Target: B-Tier analytical package with prepared Lean capstone  
Package: `attack-on-primes`  
Provider observation: `randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`

The construction is universal in the integer `N`. It does not select a
Mersenne number, record candidate, arithmetic progression, or any other
example.

## 1. Divisor spectrum and ground state

For every `N > 1`, let

\[
\Sigma_N=\{q\in\mathbb N:2\le q\le N,\ q\mid N\}.
\]

This finite spectrum is nonempty and has the unique least point

\[
\boxed{\min\Sigma_N=\operatorname{minFac}(N).}
\]

Equivalently,

\[
q=\operatorname{minFac}(N)
\iff
q\in\Sigma_N\ \wedge\ \forall r\in\Sigma_N,\ q\le r.
\]

This is the discrete spectral input. No sequential factor search is part of
the analytical construction.

## 2. Exponential feature map and covariance kernel

Define

\[
\phi_s(q)=e^{-sq},
\qquad
K_N(s,t)=\sum_{q\in\Sigma_N}\phi_s(q)\phi_t(q)
          =\sum_{q\in\Sigma_N}e^{-(s+t)q}.
\]

Let

\[
\Phi_N(s)=(\phi_s(q))_{q\in\Sigma_N}
\in\mathbb R^{\Sigma_N}.
\]

Then

\[
\boxed{K_N(s,t)=\langle\Phi_N(s),\Phi_N(t)\rangle.}
\]

Hence every finite evaluation matrix is a Gram matrix:

\[
\bigl(K_N(s_i,s_j)\bigr)_{i,j}
=
\operatorname{Gram}\bigl(\Phi_N(s_i)\bigr)_i,
\]

and therefore

\[
\boxed{K_N\text{ is symmetric and positive semidefinite}.}
\]

Equivalently, for every finite real family `(c_i,s_i)`,

\[
\sum_{i,j}c_ic_jK_N(s_i,s_j)
=
\sum_{q\in\Sigma_N}
\left(\sum_i c_i e^{-s_iq}\right)^2
\ge0.
\]

Thus `K_N` is a legitimate finite-rank covariance kernel before any
probabilistic realization is chosen.

## 3. Variance and normalized ground-state mass

The GP variance is

\[
V_N(s)=K_N(s,s)=\sum_{q\in\Sigma_N}e^{-2sq}.
\]

Writing

\[
m=\operatorname{minFac}(N),
\]

its normalized form is

\[
\widetilde V_N(s)
=e^{2sm}V_N(s)
=
\sum_{q\in\Sigma_N}e^{-2s(q-m)}.
\]

The unique term with `q=m` is identically one. Every other term tends to zero.
Consequently,

\[
\boxed{\widetilde V_N(s)\longrightarrow1.}
\]

This is the exact normalized-variance coordinate of `minFac`.

## 4. Free-energy recovery

Define

\[
F_N(s)=-\frac{1}{2s}\log V_N(s),
\qquad s\ne0.
\]

The exact relation

\[
F_N(s)
=m-\frac{\log\widetilde V_N(s)}{2s}
\]

and `\widetilde V_N(s)\to1` give

\[
\boxed{
\operatorname{minFac}(N)
=
-\lim_{s\to\infty}
\frac{1}{2s}\log K_N(s,s).}
\]

This is the finite-spectrum Laplace principle for the divisor measure

\[
\mu_N=\sum_{q\in\Sigma_N}\delta_q.
\]

## 5. Gibbs mean

Define the first spectral moment

\[
M_N(s)=\sum_{q\in\Sigma_N}q e^{-2sq}
\]

and the Gibbs mean

\[
G_N(s)=\frac{M_N(s)}{V_N(s)}.
\]

Ground-state normalization gives

\[
e^{2sm}M_N(s)
=
\sum_{q\in\Sigma_N}q e^{-2s(q-m)}
\longrightarrow m,
\]

while `e^{2sm}V_N(s)\to1`. Therefore

\[
\boxed{G_N(s)\longrightarrow\operatorname{minFac}(N).}
\]

The convergence is a finite Gibbs concentration theorem: the thermal spectral
measure collapses onto the unique divisor ground state.

## 6. Logarithmic-slope recovery

Termwise differentiation of the finite partition function gives

\[
V_N'(s)=-2M_N(s).
\]

Since `V_N(s)>0`,

\[
-\frac12\frac{d}{ds}\log V_N(s)
=
\frac{M_N(s)}{V_N(s)}
=G_N(s).
\]

Hence the same integer is recovered from the logarithmic slope:

\[
\boxed{
\operatorname{minFac}(N)
=
-\frac12\lim_{s\to\infty}
\frac{d}{ds}\log K_N(s,s).}
\]

The analytical identifications are now organized as

\[
\boxed{
\begin{aligned}
\operatorname{minFac}(N)
&=\text{ground spectral point}\\
&=\text{free-energy limit}\\
&=\text{Gibbs-mean limit}\\
&=\text{logarithmic-slope limit}.
\end{aligned}}
\]

## 7. Prepared Lean source map

### Base spectrum, variance and free energy

Source: [`MinFacGP.lean`](MinFacGP.lean)

- `MinFacGP.MINFAC_EQ_IFF_DIVISOR_GP_GROUND_STATE`
- `MinFacGP.Analytic.kernel_eq_laplace`
- `MinFacGP.Analytic.variance_eq_laplace`
- `MinFacGP.Analytic.normalizedVariance_tendsto_one`
- `MinFacGP.Analytic.freeEnergy_tendsto_minFac`
- `MinFacGP.Analytic.ANALYTIC_MINFAC_ENCODING`

Audit surface: [`MinFacGPWorkCheck.lean`](MinFacGPWorkCheck.lean)

### Gibbs and logarithmic-slope coordinates

Source: [`MinFacGPGibbs.lean`](MinFacGPGibbs.lean)

- `MinFacGP.Analytic.normalizedFirstMoment_tendsto_minFac`
- `MinFacGP.Analytic.gibbsMean_tendsto_minFac`
- `MinFacGP.Analytic.variance_hasDerivAt`
- `MinFacGP.Analytic.log_variance_hasDerivAt`
- `MinFacGP.Analytic.logarithmicSlope_eq_gibbsMean`
- `MinFacGP.Analytic.logarithmicSlope_tendsto_minFac`
- `MinFacGP.Analytic.GIBBS_MINFAC_ENCODING`

Audit surface: [`MinFacGPGibbsWorkCheck.lean`](MinFacGPGibbsWorkCheck.lean)

### Covariance-kernel layer

Source: [`MinFacGPKernel.lean`](MinFacGPKernel.lean)

- `MinFacGP.Analytic.featureVector`
- `MinFacGP.Analytic.kernel_eq_inner_featureVector`
- `MinFacGP.Analytic.kernelMatrix_eq_gram`
- `MinFacGP.Analytic.kernelMatrix_posSemidef`
- `MinFacGP.Analytic.kernel_isPositiveSemidefinite`
- `MinFacGP.Analytic.DIVISOR_GP_COVARIANCE_KERNEL`

Audit surface: [`MinFacGPKernelWorkCheck.lean`](MinFacGPKernelWorkCheck.lean)

### Consolidated capstone

Source: [`MinFacGPAnalytic.lean`](MinFacGPAnalytic.lean)

```lean
MinFacGP.Analytic.FULL_ANALYTIC_MINFAC_ENCODING
    {N : ℕ} (hN : 1 < N) :
    MinFacGP.Analytic.FullAnalyticMinFacEncoding N
```

The expanded endpoint simultaneously supplies:

```text
covariance kernel
∧ free-energy recovery
∧ normalized-variance recovery
∧ Gibbs-mean recovery
∧ logarithmic-slope recovery.
```

Audit surface: [`MinFacGPAnalyticWorkCheck.lean`](MinFacGPAnalyticWorkCheck.lean)

## 8. Quantitative strengthening still separated

Let `D_N=|\Sigma_N|`. The B-Tier remainder estimate is

\[
0\le
\widetilde V_N(s)-1
\le
(D_N-1)e^{-2s}
\qquad(s\ge0).
\]

It yields

\[
m-\frac{\log D_N}{2s}
\le F_N(s)\le m.
\]

Since `D_N\le N`, every `s>\log N` satisfies

\[
m-\frac12<F_N(s)\le m,
\]

and therefore

\[
\boxed{
\operatorname{minFac}(N)
=
\left\lceil
-\frac{1}{2s}\log K_N(s,s)
\right\rceil,
\qquad s>\log N.}
\]

The asymptotic analytical package is represented in prepared Lean source. The
explicit remainder inequality and finite-parameter ceiling theorem remain the
next independent quantitative source layer.

## 9. Scope

The package deliberately excludes:

- chosen numerical examples;
- record-prime or Mersenne specialization;
- arithmetic-progression restriction;
- dyadic `(k,t)` coordinates;
- sequential factor search;
- killed shifts or nilpotency machines;
- any claim that evaluating the divisor partition function is computationally
  cheaper than the original arithmetic problem.

## 10. Evidence boundary

All files are prepared source on `main`. No Lean, Lake, or kernel command was
run in the assistant workspace. No native WSL-Leaner worker has been assigned
to these targets. Compilation, theorem-level axiom output, and a native work
pass remain unobserved. Prepared code is not a verified proof, final
certification, database admission, or computational evaluation of `minFac`.
