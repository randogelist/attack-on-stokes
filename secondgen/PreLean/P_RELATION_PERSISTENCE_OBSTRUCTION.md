# Numerical relations do not automatically persist under FDSP deformation

**Endpoint:** P_RELATION_PERSISTENCE_OBSTRUCTION  
**Status:** exact logical obstruction with counterexample; source-level architecture correction.  
**Purpose:** isolate the missing implication between FDSP function/germ independence and numerical boundary-value independence.

## 1. The invalid inference

The tempting argument is:

1. A numerical polynomial relation holds at the boundary point:
   (P(Z)=0).
2. The FDSP family has algebraically independent function/germ coordinates.
3. Therefore the numerical relation is impossible.

This inference is invalid unless the numerical relation can first be lifted to a polynomial relation among the function/germ coordinates.

Algebraic independence of functions is a statement that no nonzero polynomial vanishes identically as a function/germ. It does not say that no polynomial vanishes at one selected evaluation point.

## 2. Minimal counterexample

Take the one-variable analytic function
[
 f(t)=t
]
as a germ at (t=0). It is algebraically independent over (mathbb C): if
(Q\in\mathbb C[X]) is nonzero, then (Q(f(t))=Q(t)) is not the zero
analytic germ.

But its boundary value is
[
 f(0)=0,
]
which satisfies the nonzero polynomial relation
[
 P(X)=X,qquad P(f(0))=0.
]

Moreover,
[
 f'(0)=1\ne0.
]
Thus all three statements coexist:
- the function germ is algebraically independent;
- its boundary value is algebraic;
- the boundary deformation has a nonzero derivative and leaves the relation locus transversely.

This is exactly why a full-rank boundary Jacobian cannot by itself prove numerical algebraic independence.

## 3. What the FDSP boundary Jacobian does prove

The source-grounded construction in FDSP_BOUNDARY_PRODUCT_JACOBIAN.md proves that for every finite coordinate set I there is an analytic product deformation
[
\Phi_I(t),\qquad \Phi_I(0)=Z_I,
]
with invertible Jacobian at zero.

For every minimal nonzero relation P at Z_I, its gradient is nonzero and there is a tangent u with
[
\left.\frac{d}{d\varepsilon}
P(\Phi_I(\varepsilon u))\right|_{\varepsilon=0}\ne0.
]

Consequently the analytic function
[
\varepsilon\mapsto P(\Phi_I(\varepsilon u))
]
has a simple zero at zero (its constant term is zero and its first derivative
is nonzero). It is therefore not identically zero near zero.

This is a genuine and useful geometric conclusion: the deformation crosses
the polynomial relation hypersurface transversely.

It is not a contradiction to P(Z_I)=0.

## 4. The missing lift/persistence theorem

To use FDSP function-germ algebraic independence, one needs an additional
map from a numerical relation P(Z_I)=0 to a relation among the parent
function/germ generators. A sufficient form would be:

[
P(Z_I)=0
\quad\Longrightarrow\quad
\widetilde P(\mathcal F_I)=0
\quad\text{as a function/germ},
]
where:
- (mathcal F_I) is the exact parent FDSP2 family;
- (widetilde P) is a nonzero polynomial over the permitted coefficient
  field;
- evaluation of (widetilde P) at the designated boundary point recovers
  P(Z_I), and the lift is injective on nonzero P.

If such a lift were proved, parent algebraic independence would force
(widetilde P=0), contradicting nonzeroness. But no such lift follows from
the mixed-evaluation identity, coefficient positivity, or the boundary
Jacobian.

A weaker alternative is a direct arithmetic identity proving that every
numerical relation persists on a nontrivial analytic parameter set. Again,
this must be independently established.

## 5. Revised role of P-ADMISSION

P-ADMISSION should therefore be interpreted as a finite relation-detection
interface, not yet as an unconditional relation-elimination theorem.

For a hypothetical minimal relation:
1. the gradient is nonzero;
2. the finite GP Gram matrix gives a unique Riesz representative once a
   strict cutoff is supplied;
3. the FDSP boundary product deformation detects the gradient;
4. the resulting scalar analytic function has a simple zero at the boundary.

The remaining step is to show that this simple-zero scalar function must
vanish identically, or otherwise contradict an independent FDSP arithmetic
constraint. Neither is currently proved.

## 6. Evidence/status correction

- BX-08: minimal-relation gradient — complete on paper.
- BX-09: abstract finite Jacobian separation criterion — complete on paper.
- BX-10: explicit FDSP2 boundary product Jacobian — complete on paper as a
  tangent-rank and transversality statement.
- WX-01: numerical boundary relation to FDSP function/germ relation lift —
  remains open.
- WX-07: exact relation-ideal completeness / GLOBAL_P_CLOSURE — remains open.

No odd-zeta numerical algebraic independence or irrationality conclusion is
deduced from BX-10 alone.
