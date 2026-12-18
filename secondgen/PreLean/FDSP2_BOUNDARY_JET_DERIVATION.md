# FDSP2 boundary-jet derivation

**Endpoint:** FDSP2_BOUNDARY_JET_IDENTITY  
**Target coordinates:** (Z_{k,m}=\zeta^{(m)}(2k+3))  
**Status:** On-paper derivation conditional on the parent analytic identities; numerical algebraic-independence transfer remains WX.

## 1. Exact parent definitions

The current FDSP2 source defines
[
 A_c(z)=\sum_{j\geq0} a_jz^j,
 \qquad a_j=\operatorname{coeff}(b,c,j),
]
with
[
 a_0=1,\qquad
 a_{j+1}=\operatorname{variableTerm}(b,\sigma,c,j).
]
The source theorem `weight_iteratedDeriv_zero` states
[
 A_c^{(\ell)}(0)=\ell!a_\ell.
]

The untwisted transform is
[
 F_{A_c}(s,t)=
 \sum_{n\geq1}A_c(t/n^2)n^{-s},
]
initially on its right half-plane of convergence.

The parent `mixed_eval` theorem is stronger in its parameter statement than
the public hypertranscendence indexing: its parameter (t\in\mathbb C) is
unrestricted. For (\operatorname{Re}s>1), it identifies
[
 \partial_s^m\partial_t^\ell F_{A_c}(s,t)
 =
 \sum_{n\geq1}
 (-\log n)^m
 \frac{A_c^{(\ell)}(t/n^2)}{(n^2)^\ell}
 n^{-s},
]
with the exact series interpretation supplied by the parent L-series
coefficient theorem.

## 2. Specialize the evaluation identity at t=0

At (t=0),
[
 A_c^{(\ell)}(0)=\ell!a_\ell.
]
Therefore
[
 \begin{aligned}
 \partial_s^m\partial_t^\ell F_{A_c}(s,0)
 &=\ell!a_\ell
   \sum_{n\geq1}(-\log n)^m n^{-(s+2\ell)}\\
 &=\ell!a_\ell\,\zeta^{(m)}(s+2\ell),
 \end{aligned}
]
where the final equality is the standard differentiated Dirichlet series
for the Riemann zeta function in its absolute-convergence half-plane.

At (s=3),
[
 \boxed{
 \partial_s^m\partial_t^\ell F_{A_c}(3,0)
 =\ell!a_\ell\zeta^{(m)}(2\ell+3).
 }
]

For (a_\ell\ne0), this gives the exact coordinate extraction
[
 \boxed{
 \zeta^{(m)}(2\ell+3)
 =
 \frac{\partial_s^m\partial_t^\ell F_{A_c}(3,0)}
 {\ell!a_\ell}.
 }
]
For the admissible FDSP codes, the coefficient positivity theorem
`coeff_pos` supplies (a_\ell>0).

## 3. CORRECTION: no new t=0 analytic continuation is needed for this identity

The earlier PreLean wording treated (t=0) as though the parent mixed-jet
identity were only available for positive (t). Inspection of
`FDSP2_HYPERTRANSCENDENCE/Spine/Mixed.lean` shows that `mixed_eval` is
stated for arbitrary complex (t). Thus the evaluation identity can be
specialized directly at (t=0), provided its parent differentiability and
right-half-plane hypotheses are met.

The public `Jet` structure in `Spine/Labels.lean`, however, requires
(0<t). Consequently this correction does **not** extend the
hypertranscendence theorem to (t=0). It establishes the arithmetic boundary
coordinate identity, not independence of the boundary values.

## 4. Remaining transfer problem

The parent theorem proves algebraic independence of a family of function
germs indexed by positive dilation parameters. The displayed identity
evaluates a derivative at the boundary parameter (t=0).

A separate theorem is still needed to transfer functional algebraic
independence to this boundary specialization. In particular, one must rule
out a nonzero polynomial relation that vanishes at the selected boundary
values while the corresponding function-germ family remains algebraically
independent for every positive parameter.

No continuity argument alone proves this: algebraic independence is not
generally preserved under limits or boundary specialization.

## 5. Formalization interface

The intended Lean adapter should:

1. import the exact parent FDSP2 source module containing
   `weight_iteratedDeriv_zero` and `mixed_eval`;
2. specialize `mixed_eval` to `untwisted`, (h=0), and (t=0);
3. rewrite the weight derivative using `weight_iteratedDeriv_zero`;
4. identify the resulting coefficient series with the differentiated zeta
   Dirichlet series on (\operatorname{Re}s>1);
5. specialize (s=3) and retain the nonzero coefficient (\ell!a_\ell).

The exact theorem and import names must be checked against the pinned source
commit before creating the Lean adapter. No local Lean execution is authorized
or claimed here.
