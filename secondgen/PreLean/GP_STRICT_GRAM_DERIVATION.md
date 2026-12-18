# GP strict Gram nondegeneracy — on-paper derivation

**Endpoint:** `GP_STRICT_GRAM`  
**Status:** complete on-paper argument for the infinite Gram kernel and eventual full rank of finite truncations; Lean formalization not yet written or checked.  
**Signal:** !! — this closes the strictness question for the canonical GP monomial family.

## 1. Canonical support and features

For integers (N\geq1), put
[
 t_N=N^{-2},\qquad x_N=\log N,\qquad w_N=N^{-3}>0.
]
For (k,m\in\mathbb N), use
[
 \phi_{k,m}(N)=t_N^k(-x_N)^m
 =N^{-2k}(-\log N)^m.
]
The discrete positive measure is
[
 \mu_{GP}=\sum_{N\geq1}w_N\,\delta_{(t_N,x_N)}.
]
Its mass is (sum N^{-3}=\zeta(3)), and
[
 \int t^k(-x)^m\,d\mu_{GP}
 =\sum_{N\geq1}\frac{(-\log N)^m}{N^{2k+3}}
 =\zeta^{(m)}(2k+3).
]

For two coordinates,
[
 K_{(k,m),(\ell,r)}
 =\int \phi_{k,m}\phi_{\ell,r}\,d\mu_{GP}
 =\sum_{N\geq1}\frac{(-\log N)^{m+r}}{N^{2k+2\ell+3}}
 =\zeta^{(m+r)}(2k+2\ell+3).
]

## 2. Strict linear independence of the feature sequences

Let (I\subset\mathbb N\times\mathbb N) be finite, and suppose
[
 \sum_{(k,m)\in I}c_{k,m}N^{-2k}(-\log N)^m=0
 \qquad\text{for every integer }N\geq1.
]
Group by (k). Define the finite polynomials
[
 P_k(X)=\sum_{m:(k,m)\in I}c_{k,m}(-X)^m.
]
Then
[
 \sum_{k=0}^{K}N^{-2k}P_k(\log N)=0
 \qquad(N\geq1).
]
Assume some (P_k\) is nonzero and let (k_0) be the least such index. Multiplying by (N^{2k_0}) gives
[
 P_{k_0}(\log N)
 =-\sum_{k>k_0}N^{-2(k-k_0)}P_k(\log N).
]
For each (k>k_0), a polynomial in (log N) multiplied by (N^{-2(k-k_0)}) tends to zero as (N\to\infty). The right-hand side therefore tends to zero. Hence
[
 P_{k_0}(\log N)\longrightarrow0.
]
But a nonzero real or complex polynomial cannot tend to zero along an unbounded positive sequence: a nonzero constant has nonzero constant magnitude, and a polynomial of positive degree has magnitude tending to infinity. Contradiction.

Thus every (P_k=0), and all (c_{k,m}=0). Therefore the family
[
 \{N\mapsto N^{-2k}(-\log N)^m\}_{(k,m)\in I}
]
is linearly independent for every finite (I).

## 3. Strict positive definiteness of the infinite Gram kernel

For a finite coefficient family (c:I\to\mathbb C),
[
 \begin{aligned}
 c^*K_Ic
 &=\sum_{N\geq1}N^{-3}
   \left|\sum_{(k,m)\in I}
      c_{k,m}N^{-2k}(-\log N)^m\right|^2.
 \end{aligned}
]
All summands are nonnegative and every weight (N^{-3}) is strictly positive.

If (c^*K_Ic=0), every summand must vanish. Thus the feature combination vanishes for every (N\geq1). By Section 2, all coefficients are zero.

Consequently
[
 \boxed{K_I\text{ is positive definite for every finite }I.}
]

This proves strict positive definiteness of the limiting GP Gram kernel, not merely positive semidefiniteness.

## 4. Eventual full rank of finite truncations

For (M\in\mathbb N), let (K_I^{(M)}) be the Gram matrix using only (1\leq N\leq M).

The row vectors
[
 r_N=(\phi_{k,m}(N))_{(k,m)\in I}\in\mathbb C^{|I|}
]
span all of (mathbb C^{|I|}). Otherwise their span would be a proper subspace, so there would exist a nonzero coefficient vector (c) orthogonal to every (r_N), contradicting Section 2.

Since the coefficient space is finite-dimensional, finitely many rows already span it. Choose (N_1,\ldots,N_d) spanning, where (d=|I|), and let (M_0=\max_jN_j). Then for every (M\geq M_0), the first (M) rows span the full coordinate space. Hence
[
 \boxed{K_I^{(M)}\text{ is positive definite for all }M\geq M_0.}
]

No uniform value of (M_0) is asserted; it may depend on (I).

## 5. Consequences for secondgen

1. The finite GP feature quadratic is a genuine Gram quadratic.
2. The limiting GP Gram matrix is strictly positive definite on every finite set of distinct ((k,m)) coordinates.
3. Its finite truncations become strictly positive definite after a finite, index-set-dependent cutoff.
4. Therefore finite inverse-Gram expressions are legitimate once the cutoff bound (M\geq M_0(I)) has been established.
5. This is a property of the GP feature system. It does not establish algebraic independence of the numerical zeta values, FDSP boundary specialization, or AHVRPNT intertwining.

## 6. Lean formalization plan

Formalize in separate lemmas:

- `polyLogDecay`: for (d\geq1) and a polynomial (P), (N^{-2d}P(\log N)\to0).
- `featureLinearIndependent`: minimal-(k) argument above.
- `gpGram_eq_sum_sq`: quadratic form equals the weighted sum of squared feature combinations.
- `gpGram_posDef`: zero quadratic form implies all coefficients vanish.
- `eventually_finiteGram_posDef`: finite row-span argument and finite-dimensional rank.

The analytic decay lemma should use an exponential substitution or a standard logarithm-versus-power limit. The linear-algebra step should be isolated from the analytic estimate.

No Lean compilation, kernel check, or worker verification has been performed.
