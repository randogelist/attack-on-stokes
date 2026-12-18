# FDSP₂ boundary product Jacobian — full finite tangent rank

**Endpoint:** `FDSP2_BOUNDARY_PRODUCT_JACOBIAN`  
**Status:** complete on-paper derivation from the parent FDSP₂ analytic identities; Lean formalization pending.  
**Signal:** !! — supplies an explicit diagonal, nonzero Jacobian for every finite odd-zeta derivative coordinate block.

## 1. Source-grounded analytic family

Fix admissible parent FDSP₂ data (b,\sigma,c), with (b\geq2), and write
[
 A(z)=A_c(z)=\sum_{j\geq0}a_jz^j,
 \qquad a_j=\operatorname{coeff}(b,c,j).
]
The parent source proves:
- (A) is entire;
- (A^{(j)}(0)=j!a_j);
- (a_j>0) for every (j);
- the mixed-evaluation identity is valid for arbitrary complex dilation (t), not only (t>0).

For the untwisted transform
[
 F(s,t)=\sum_{n\geq1}A(t/n^2)n^{-s},
]
the parent `mixed_eval` theorem gives, for (\operatorname{Re}s>1),
[
 \partial_s^m\partial_t^k F(s,t)
 =\sum_{n\geq1}(-\log n)^m
   \frac{A^{(k)}(t/n^2)}{n^{2k}n^s}.
]

## 2. Normalize each arithmetic coordinate

For every (k,m\geq0), define the one-variable analytic coordinate
[
 G_{k,m}(t)
 =\frac{1}{k!a_k}
   \left.\partial_s^m\partial_t^kF(s,t)\right|_{s=3}.
]
The denominator is nonzero because (a_k>0).

At the boundary (t=0), the Taylor coefficient identity gives
[
 \begin{aligned}
 G_{k,m}(0)
 &=\frac{1}{k!a_k}
   \sum_{n\geq1}(-\log n)^m
   \frac{k!a_k}{n^{2k+3}}\\
 &=\sum_{n\geq1}\frac{(-\log n)^m}{n^{2k+3}}\\
 &=\zeta^{(m)}(2k+3).
 \end{aligned}
]
Thus (G_{k,m}(0)) is exactly the GP arithmetic coordinate (Z_{k,m}).

## 3. The derivative is explicitly nonzero

Differentiating in (t) raises the weight derivative order by one:
[
 \begin{aligned}
 G'_{k,m}(0)
 &=\frac{1}{k!a_k}
   \left.\partial_s^m\partial_t^{k+1}F(s,t)\right|_{(s,t)=(3,0)}\\
 &=\frac{(k+1)!a_{k+1}}{k!a_k}
   \sum_{n\geq1}\frac{(-\log n)^m}{n^{2k+5}}\\
 &=\boxed{
   (k+1)\frac{a_{k+1}}{a_k}
   \zeta^{(m)}(2k+5).
   }
 \end{aligned}
]

Every factor is nonzero:
- (k+1>0);
- (a_{k+1}/a_k>0);
- for real (s>1),
  [
  \zeta^{(m)}(s)
  =\sum_{n\geq1}\frac{(-\log n)^m}{n^s}
  ]
  has strict sign ((-1)^m). For (m=0) every term is positive; for
  (m>0), the (n=1) term is zero and every (n\geq2) term has the
  same strict sign.

Therefore
[
 \boxed{G'_{k,m}(0)\ne0\quad\text{for all }k,m\geq0.}
]

## 4. Independent boundary-dilation product

Let (I\subset\mathbb N\times\mathbb N) be finite. Introduce one
independent dilation variable (t_i) for each coordinate (i=(k,m)\in I):
[
 \Phi_I:\mathbb C^I\to\mathbb C^I,
 \qquad
 (\Phi_I(t))_{(k,m)}=G_{k,m}(t_{(k,m)}).
]
At the origin,
[
 \Phi_I(0)=
 (\zeta^{(m)}(2k+3))_{(k,m)\in I}=Z_I.
]
Its Jacobian is diagonal:
[
 D\Phi_I(0)_{i,j}
 =\begin{cases}
 G_i'(0),&i=j,\\
 0,&i\ne j.
 \end{cases}
]
Hence
[
 \boxed{
 \det D\Phi_I(0)
 =\prod_{(k,m)\in I}
 (k+1)\frac{a_{k+1}}{a_k}\zeta^{(m)}(2k+5)
 \ne0.
 }
]

By the complex inverse function theorem, (Phi_I) is a local biholomorphism
at the boundary point (0). In particular, its derivative is surjective:
[
 \boxed{\operatorname{rank}D\Phi_I(0)=|I|.}
]
The positive real orthant (t_i>0) supplies admissible one-sided
dilations; the analytic extension to complex (t_i) supplies the
neighborhood required for the inverse function theorem.

## 5. P-functional tangent separation

Suppose (P\) is a nonzero minimal-degree polynomial relation among the
finite coordinates (Z_I). The minimal-relation gradient theorem gives
[
 g=\nabla P(Z_I)\ne0.
]
Since (D\Phi_I(0)) is invertible, there exists (u\in\mathbb C^I)
such that
[
 \boxed{
 \mathfrak P_P(D\Phi_I(0)u)
 =g^TD\Phi_I(0)u\ne0.
 }
]
Indeed, choose (u=(D\Phi_I(0))^{-1}e_j) for any coordinate (j) with
(g_j\ne0); the response is (g_j).

This proves full tangent separation for the explicit independent-dilation
product family at the boundary.

## 6. Important scope boundary

This result proves a full-rank analytic deformation of every finite
arithmetic coordinate block. It does **not** prove that a polynomial
relation at the single point (Z_I) persists along the deformation, nor
does it prove that the numerical relation ideal is zero.

It also does not invoke the parent FDSP₂ algebraic-independence theorem:
the rank computation follows from the explicit mixed-derivative identity,
coefficient positivity, and nonvanishing of real zeta derivatives.

The parent public `Jet` structure labels positive dilations (t>0), while
the rank is computed at the boundary (t=0). The analytic transform and
mixed-evaluation theorem extend to all complex (t), so the boundary
Jacobian is legitimate as an analytic germ. Any use of the positive-(t)
hypertranscendence theorem still requires a separate boundary-specialization
argument.

## 7. Exact Lean formalization route

For a fixed finite (I):

1. Define (G_{k,m}(t)) using the parent `transform` and
   `iteratedDeriv` declarations, normalized by (k!\,a_k).
2. Prove `G_zero` from `mixed_eval` at (t=0) and
   `weight_iteratedDeriv_zero`.
3. Prove `G_deriv_zero` by identifying the derivative with the
   ((k+1))-st weight derivative and applying the same parent identities.
4. Prove `riemannZeta_iteratedDeriv_sign_ne_zero` from the differentiated
   Dirichlet series on the real half-plane (s>1).
5. Define the finite product map `Phi I` and prove its Jacobian is diagonal.
6. Prove its determinant is the finite product of the nonzero diagonal
   entries.
7. Apply the finite-dimensional inverse/Jacobian rank theorem.
8. Combine with `P_MINIMAL_RELATION_GRADIENT` to obtain the nonzero
   P-functional tangent response.

No Lean compilation, kernel verification, or worker submission is claimed.


## 8. Scope clarification

The full-rank statement is at the boundary point (t_i=0) in the analytic
extension of the FDSP transform. It proves that the boundary P-covector is
detected by an explicit analytic tangent. It does not assert that the public
positive-(t) Jet-indexed hypertranscendence theorem itself includes the
boundary. Nor does it assert persistence of a numerical polynomial relation
along the deformation.


## 9. Explicit separating tangent

Let (g=\nabla P(Z_I)\ne0), and choose (i_0=(k_0,m_0)\in I)
with (g_{i_0}\ne0). Put
[
 d_{i_0}=G'_{k_0,m_0}(0)\ne0,
 \qquad
 u_{i_0}=d_{i_0}^{-1},\quad u_i=0\ (i\ne i_0).
]
Since the Jacobian is diagonal,
[
 D\Phi_I(0)u=e_{i_0}.
]
Therefore the P-functional response is exactly
[
 \boxed{
 \mathfrak P_P(D\Phi_I(0)u)=g_{i_0}\ne0.
 }
]
This gives a concrete separating tangent, not merely an abstract rank
statement.


## 10. Correction: product-map rank versus native FDSP admissibility

The diagonal Jacobian calculation is valid for the explicitly defined
product map Phi_I with independent variables t_i. However, the inspected
parent FDSP2 transform is a one-parameter family F(s,t) with one shared
dilation variable t. The source does not currently provide independent
coordinatewise dilation parameters t_(k,m) inside one native FDSP object.

Therefore:
- The product map Phi_I is a valid analytic construction assembled from
  copies of the one-coordinate analytic functions G_(k,m).
- Its Jacobian is diagonal and invertible.
- It has not been established that this product map is an admissible
  deformation in the original FDSP2 family or is covered by its
  hypertranscendence theorem.
- The actual shared-t map has at most one-dimensional parameter tangent
  image, so it cannot establish full rank for arbitrary |I| > 1.

The earlier BX-10 conclusion must be restricted to the abstract product-map
calculation. Native FDSP2 tangent separation for arbitrary finite I remains
open until the source supplies a legitimate independent-parameter
extension, or a different full-rank parameter family is derived.

No numerical independence conclusion follows from this product-map
construction.
