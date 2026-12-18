# P-admission / GP Gram Riesz representation

**Endpoint:** `P_ADMISSION_GP_RIESZ_REPRESENTATION`  
**Status:** complete finite-dimensional on-paper theorem; Lean formalization pending.  
**Purpose:** represent the differential P-functional intrinsically in the GP Gram geometry.

## 1. Finite coordinate setup

Let (I) be finite. By GP_STRICT_GRAM, there is a cutoff (M_0(I))
such that every truncation (M\geq M_0(I)) has a strictly positive-definite
Gram matrix
[
 K_I^{(M)}=(K_{ij}^{(M)})_{i,j\in I},\qquad
 K_{ij}^{(M)}
 =\sum_{1\leq N\leq M}N^{-3}\phi_i(N)\phi_j(N),
]
where
[
 \phi_{(k,m)}(N)=N^{-2k}(-\log N)^m.
]
Fix any (M\geq M_0(I)). Then (K_I^{(M)}) is real symmetric positive
definite and hence invertible.

Let (P\in\mathbb Q[X_i:i\in I]), evaluated at
(Z=(\zeta^{(m)}(2k+3))_{i\in I}). Define
[
 g_i=\left(\frac{\partial P}{\partial X_i}\right)(Z),
 \qquad
 \mathfrak P_P(h)=\sum_{i\in I}g_i h_i.
]

## 2. Unique Gram representative

Set
[
 r=(K_I^{(M)})^{-1}g.
]
Then (K_I^{(M)}r=g). Extend the real Gram pairing bilinearly to complex
vectors:
[
 B_M(u,v)=u^T K_I^{(M)}v.
]
For every (h\in\mathbb C^I),
[
 B_M(r,h)
 =r^TK_I^{(M)}h
 =(K_I^{(M)}r)^Th
 =g^Th
 =\mathfrak P_P(h).
]
Therefore
[
 \boxed{\mathfrak P_P(h)=B_M(r,h).}
]

This is the exact representation matching the current complex-linear
P-functional definition. On real vectors, (B_M) is the positive-definite
inner product associated with (K_I^{(M)}). On complex vectors it is its
nondegenerate bilinear extension, not a Hermitian inner product.

The representative is unique: if (B_M(r_1-r_2,h)=0) for every (h),
nondegeneracy of (K_I^{(M)}) gives (r_1=r_2).

## 3. Dual norm identity

On the real coordinate space,
[
 \boxed{
 \|\mathfrak P_P\|_{K_M,*}^2
 =g^T(K_I^{(M)})^{-1}g
 =r^TK_I^{(M)}r
 =\|r\|_{K_M}^2.
 }
]
For complex tangent vectors, retain the bilinear representation above.
If a Hermitian norm is required, define the associated conjugate-linear
functional convention separately rather than silently identifying it with
the current (g^Th) convention.

It follows that
[
 \mathfrak P_P=0
 \iff g=0
 \iff r=0.
]
For a nonzero minimal-degree polynomial relation over a characteristic-zero
field, at least one evaluated partial derivative is nonzero. Therefore its
P-functional has a nonzero Riesz representative on any coordinate block
containing the polynomial's support.

This conclusion does not require the relation itself to be false. It says
that a hypothetical minimal relation has a nontrivial first-order
differential observable.

## 4. What this closes

The finite P-functional can be represented entirely inside the GP Gram
geometry:
[
 \boxed{
 P\text{-functional}
 \longleftrightarrow
 \text{GP Gram Riesz vector}.
 }
]

This supplies a canonical finite-dimensional linear-functional
representation. It does not identify the Riesz vector with an FDSP
deformation, an AHVRPNT spectral vector, or a QQRH eigenmode. Those require
additional intertwining theorems.

## 5. Infinite-dimensional compatibility

For an increasing exhaustion (I_1\subset I_2\subset\cdots), choose
cutoffs (M_n\geq M_0(I_n)) and define
[
 r_n=(K_{I_n}^{(M_n)})^{-1}g_n.
]
These representatives need not be compatible or bounded. An
infinite-dimensional Riesz representative exists only if the P-functional
is continuous in the completed GP norm.

A sufficient condition is
[
 \sup_n g_n^T(K_{I_n}^{(M_n)})^{-1}g_n<\infty
]
together with consistency of the finite restrictions. This is a separate
uniform-bound obligation; finite strict positivity alone does not provide it.

## 6. Consequence for the secondgen spine

The finite path becomes
[
 \text{polynomial relation}
 \to \nabla P(Z)
 \to \mathfrak P_P
 \to r_P=(K_I^{(M)})^{-1}\nabla P(Z)
 \to \text{GP Gram observable}.
]

The next nontrivial bridge is to identify the FDSP deformation tangent
(DF(c_0)u) with the GP tangent (h), then show that the same Riesz vector
is transported by a separately constructed AHVRPNT test-function map.

No algebraic independence conclusion follows from this finite Riesz
representation alone.
