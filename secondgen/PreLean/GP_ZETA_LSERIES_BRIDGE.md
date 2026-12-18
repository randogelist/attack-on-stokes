# GP moments to Mathlib zeta derivatives — formalization bridge

**Endpoint:** `GP_ZETA_LSERIES_BRIDGE`  
**Status:** exact analytic identity established on paper; Lean adapter plan source-inspected, not compiled.

## 1. Relevant Mathlib interfaces

The pinned NativeMathlib source inspected for this project provides:

- `riemannZeta` and `zeta_eq_tsum_one_div_nat_cpow` for
  (1<\operatorname{Re}s), in
  `Mathlib.NumberTheory.LSeries.RiemannZeta`.
- `LSeries.term`, `LSeries`, and `LSeriesSummable`, with the zero-index
  term defined to be zero, in `Mathlib.NumberTheory.LSeries.Basic`.
- `LSeries.logMul` and
  `LSeries_iteratedDeriv` in
  `Mathlib.NumberTheory.LSeries.Deriv`.
- `LSeries_smul` and finite/linear coefficient transport in
  `Mathlib.NumberTheory.LSeries.Linearity`.

The derivative identity is
[
 \operatorname{iteratedDeriv}_m(LSeries(f))(s)
 =(-1)^mLSeries(\operatorname{logMul}^{[m]}f)(s)
]
when the real part of (s) exceeds the abscissa of absolute convergence.

## 2. Zeta as the constant-coefficient L-series

For (1<\operatorname{Re}s), the Mathlib theorem
[
 \zeta(s)=\sum_{n\geq0}\frac1{n^s}
]
and the zero-term convention of `LSeries.term` identify
[
 \boxed{\zeta(s)=LSeries(\mathbf 1)(s).}
]
Here (mathbf 1(n)=1) for all natural (n); the L-series term at (n=0)
is zero by definition, agreeing with the convergent zeta series.

Applying `LSeries_iteratedDeriv` to this identity on the open half-plane
gives
[
 \boxed{
 \zeta^{(m)}(s)
 =LSeries\big(n\mapsto(-\log n)^m\big)(s).
 }
]
The sign is important: each complex derivative contributes a factor
(-\log n).

## 3. Shifted odd-coordinate identity

For (k,m\geq0), use the coefficient sequence
[
 c_{k,m}(n)=
 \begin{cases}
 0,&n=0,\\
 (-\log n)^m n^{-2k},&n\geq1.
 \end{cases}
]
At (s=3),
[
 \begin{aligned}
 LSeries(c_{k,m})(3)
 &=\sum_{n\geq1}
   \frac{(-\log n)^m}{n^{2k}n^3}\\
 &=\zeta^{(m)}(2k+3).
 \end{aligned}
]
This is exactly the GP moment identity in the L-series indexing convention.

For the FDSP₂ boundary coefficient, (a_\ell=\operatorname{coeff}(b,c,\ell)),
the coefficient sequence at (t=0) is
[
 b_{\ell,m}(n)=
 \begin{cases}
 0,&n=0,\\
 \ell!a_\ell(-\log n)^m n^{-2\ell},&n\geq1.
 \end{cases}
]
Thus
[
 \boxed{
 LSeries(b_{\ell,m})(3)
 =\ell!a_\ell\zeta^{(m)}(2\ell+3).
 }
]

## 4. Formalization steps

1. Prove `riemannZeta_eq_LSeries_one` on `1 < s.re` by rewriting
   `LSeries` as its tsum and applying
   `zeta_eq_tsum_one_div_nat_cpow`.
2. Establish the local equality on the open right half-plane, then transport
   iterated derivatives using the same
   `Filter.EventuallyEq.iteratedDeriv_eq` pattern already used in the
   parent FDSP2 `mixed_eval` proof.
3. Apply `LSeries_iteratedDeriv` to the constant coefficient sequence.
4. Prove by induction that
   `(LSeries.logMul^[m] (fun _ => 1)) n = Complex.log n ^ m`.
5. Use `LSeries_smul` to absorb ((-1)^m) into the coefficient sequence,
   yielding ((-\log n)^m).
6. Shift the exponent by (2k) using `Complex.cpow_add` and the fact that
   (2k) is a natural integer exponent.
7. Specialize at (s=3), then combine with the FDSP₂ boundary coefficient
   theorem.

## 5. Scope

This bridge proves an identity between a Dirichlet-series coefficient
representation and the numerical zeta derivatives in the absolute-convergence
half-plane. It does not prove algebraic independence of those numerical
values. The FDSP₂ function/germ independence theorem and its boundary
specialization transfer remain separate endpoints.
