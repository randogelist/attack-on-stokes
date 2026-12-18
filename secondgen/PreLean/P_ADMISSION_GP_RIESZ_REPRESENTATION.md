# P-admission / GP Gram Riesz representation

**Endpoint:** `P_ADMISSION_GP_RIESZ_REPRESENTATION`  
**Status:** complete finite-dimensional on-paper theorem; Lean formalization pending.  
**Purpose:** represent the differential P-functional intrinsically in the GP Gram geometry.

## 1. Finite coordinate setup

Let (I) be a finite index set and let (K=(K_{ij})_{i,j\in I}) be the
strictly positive-definite finite GP Gram matrix (K_I^{(M)}), with cutoff (M) chosen beyond the eventual full-rank threshold for (I):
[
 K^{(M)}_{ij}=\sum_{1\leq N\leq M}N^{-3}\phi_i(N)\phi_j(N),
 \qquad
 \phi_{(k,m)}(N)=N^{-2k}(-\log N)^m.
]
The matrix (K^{(M)}) is real symmetric positive definite. Since the current
PFunctional is complex-linear in the tangent vector without conjugating its
coefficients, extend the real Gram pairing **bilinearly** to complex vectors:
(B_K(u,v)=u^T K v). This is a complex bilinear pairing, not a Hermitian
inner product. The positive-definite norm statement is retained on the real
subspace.

Let (P\in\mathbb Q[X_i:i\in I]), and evaluate at
(Z=(\zeta^{(m)}(2k+3))_{i\in I}). Define the gradient covector
[
 g_i=\left(\frac{\partial P}{\partial X_i}\right)(Z).
]
The P-functional is
[
 \mathfrak P_P(h)=\sum_{i\in I}g_i h_i.
]

## 2. Riesz representative

Because (K) is real symmetric positive definite, it is invertible. Define
[
 r=(K^{(M)})^{-1}g.
]
Then (K^{(M)}r=g). Extend the Gram pairing bilinearly to complex vectors:
[
 B_{K^{(M)}}(u,v)=u^T K^{(M)}v.
]
For every complex tangent vector (h),
[
 B_{K^{(M)}}(r,h)=r^TK^{(M)}h=(K^{(M)}r)^Th=g^Th
 =\sum_{i\in I}g_i h_i.
]
Therefore
[
 \boxed{\mathfrak P_P(h)=B_K(r,h).}
]
This is the exact representation matching the current complex-linear
PFunctional definition. On real vectors, (B_{K^{(M)}}) is the positive-definite
inner product associated with (K^{(M)}). On complex vectors it is its
nondegenerate bilinear extension, not a Hermitian inner product.

The representative is unique: if (B_K(r_1-r_2,h)=0) for every (h),
nondegeneracy of (K^{(M)}) gives (r_1=r_2).

## 3. Dual norm identity

On the real coordinate space, the dual norm of the P-functional is
[
 \boxed{
 \|\mathfrak P_P\|_{K,*}^2
 =g^T (K^{(M)})^{-1}g
 =r^T K^{(M)} r
 =\|r\|_K^2.
 }
]
For complex tangent vectors, retain the bilinear representation above.
If a Hermitian norm is required, define the associated conjugate-linear
functional convention separately rather than silently identifying it with
the current (g^T h) convention.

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

This supplies a canonical bridge at the level of finite-dimensional
linear-functional representation. It removes the need to invent an
independent Gram pairing for the P-functional.

It does **not** yet identify the Riesz vector with an FDSP deformation,
an AHVRPNT spectral vector, or a QQRH eigenmode. Those require additional
intertwining theorems.

## 5. Infinite-dimensional compatibility

For an increasing exhaustion (I_1\subset I_2\subset\cdots), the
finite representatives (r_n=(K_{I_n}^{(M_n)})^{-1}g_n) need not be compatible or
bounded. An infinite-dimensional Riesz representative exists only if the
P-functional is continuous in the completed GP norm.

A sufficient condition is
[
 \sup_n g_n^*K_{I_n}^{-1}g_n<\infty
]
together with consistency of the finite restrictions. This is a separate
uniform-bound obligation; finite strict positivity alone does not provide it.

## 6. Consequence for the secondgen spine

The finite path becomes:
[
 \text{polynomial relation}
 \to \nabla P(Z)
 \to \mathfrak P_P
 \to r_P=(K^{(M)})^{-1}\nabla P(Z)
 \to \text{GP Gram observable}.
]

The next nontrivial bridge is to identify the FDSP deformation tangent
(D F(c_0)u) with the GP tangent (h), then show that the same Riesz vector
is transported by the AHVRPNT spectral map.

No algebraic independence conclusion follows from this finite Riesz
representation alone.
