# secondgen — PreLean audit

**Project:** APERY_AHVR_GRAM_PFA  
**Mode:** static source preparation and mathematical dependency audit  
**Status:** PRELEAN_IN_PROGRESS; no secondgen Lean target assembled or compiled  
**Repository branch:** main  
**Toolchain candidate:** Lean 4.33.0; Mathlib pin must be inherited only after package-level dependency verification.

## 1. Objective

Prepare a conservative Lean-facing spine for APERY_AHVR_GRAM_PFA. The first
integration node is P_ADMISSION. The later checkpoints are P_COHERENCE,
UNIVERSAL_P_REALIZATION, and GLOBAL_P_CLOSURE.

This PreLean phase identifies exact mathematical interfaces, imports, domains,
and unresolved bridges before writing a package that could accidentally
formalize an unjustified implication.

## 2. Source anchors inspected

- `Irrationality-operator/FDSP2_HYPERTRANSCENDENCE/README.md`
- `Irrationality-operator/FDSP2_HYPERTRANSCENDENCE/main.lean`
- `Irrationality-operator/FDSN_OZDI_PRIME_LIFT/PRELEAN_AUDIT.md`
- `Irrationality-operator/FDSP2_CLASSICAL_SCHANUEL_MATCH/PRELEAN_AUDIT.md`

The FDSP2 parent README records an R4 native work pass for a specific earlier
source revision and separately records that final certification, database
admission, and publication certification were outstanding. That historical
receipt is not automatically inherited by secondgen, by a copied module, or
by a new adapter. The current source root and exact theorem declarations must
be rechecked against the commit consumed by secondgen.

The parent FDSP2 theorem is functional differential algebraic independence
for its indexed family of function germs over its stated coefficient field.
It does not, by itself, assert algebraic independence of numerical odd-zeta
values or of their numerical derivatives.

## 3. Exact arithmetic moment foundation

For (k,m\geq0), let
[
 Z_{k,m}=\zeta^{(m)}(2k+3).
]
Define the positive discrete measure
[
 \mu_{GP}
 =\sum_{n\geq1}n^{-3}\,
   \delta_{(n^{-2},\log n)}
]
on ((0,1]\times[0,\infty)). Then
[
 \int t^kx^m\,d\mu_{GP}(t,x)
 =\sum_{n\geq1}\frac{(\log n)^m}{n^{2k+3}}
 =(-1)^m\zeta^{(m)}(2k+3).
]
Its total mass is
[
 \mu_{GP}(\Omega)=\zeta(3).
]
Thus the normalized measure (\widehat\mu_{GP}=\mu_{GP}/\zeta(3))
is a probability measure. The equality of the total mass with the Apéry
constant is exact; the classical Apéry recurrence/limit is a separate
rational-approximation representation of that same constant.

For monomial features (v_{k,m}(t,x)=t^kx^m), the Gram entries are
[
 K_{(k,m),(\ell,r)}
 =(-1)^{m+r}\zeta^{(m+r)}(2k+2\ell+6).
]
For every finite coefficient family (c),
[
 c^*Kc=\left\|\sum_{k,m}c_{k,m}v_{k,m}\right\|^2_{L^2(\mu_{GP})}
 \geq0.
]

**Correction / status:** this proves positive semidefiniteness, not strict
positive definiteness. Strictness requires proving that no nonzero finite
polynomial feature combination vanishes on the support
({(n^{-2},\log n):n\geq1}). Do not use an inverse Gram matrix or
(K^{-1}) until the relevant finite Gram matrix is proved nonsingular.

## 4. FDSP2 boundary-jet bridge

The parent source defines
[
 F_{A_c,\omega}(s,t)
 =\sum_{n\geq1}\omega(n)A_c(t/n^2)n^{-s},
 qquad
 A_c(u)=1+\sum_{j\geq0}a_{j+1}u^{j+1}
]
with its own zero-based digit and denominator conventions. For the untwisted
case, in a domain where termwise differentiation and the series expansion
are justified,
[
 \left.\partial_t^\ell F_{A_c,1}(s,t)\right|_{t=0}
 =\ell!a_\ell\zeta(s+2\ell)
]
when coefficients are indexed as (A_c(u)=1+\sum_{\ell\geq1}a_\ell u^\ell).
Consequently,
[
 \left.\partial_s^m\partial_t^\ell
 F_{A_c,1}(s,t)\right|_{(s,t)=(3,0)}
 =\ell!a_\ell\zeta^{(m)}(2\ell+3).
]

This identity is a formal target subject to a coefficient-index audit against
the actual Lean definition. The parent FDSP2 `Jet` declaration uses a
strictly positive evaluation parameter (\lambda>0), not (t=0).
Therefore the displayed boundary value is not a direct instance of the
parent hypertranscendence theorem. A separate analytic continuation /
boundary-specialization theorem is required, with convergence of all mixed
derivatives and a precise transfer of algebraic relations.

Do not infer numerical algebraic independence from the function-germ theorem.

## 5. P-functional design

For a finite index set (I\subset\mathbb N\times\mathbb N), let
(P\in\mathbb Q[X_\alpha:\alpha\in I]). Define
[
 \operatorname{ev}_Z(P)=P((Z_\alpha)_{\alpha\in I}).
]
The relation ideal is
[
 \mathcal I_I=\ker(\operatorname{ev}_Z).
]
For (P\in\mathcal I_I), define its evaluated gradient
[
 \nabla_ZP=
 \left(
 (\partial P/\partial X_\alpha)(Z)
 \right)_{\alpha\in I}.
]
The P-functional on a tangent vector (h\in\mathbb C^I) is
[
 \mathfrak P_P(h)=\sum_{\alpha\in I}
 (\partial P/\partial X_\alpha)(Z)h_\alpha.
]

A minimal-total-degree nonzero relation over a characteristic-zero field has
at least one nonzero evaluated partial derivative: otherwise every nonzero
formal partial derivative would be a lower-degree relation. This does not
show that the gradient annihilates no nonzero tangent directions. The required
separation statement is a separate full-rank / tangent-spanning obligation.

Polynomial products must be represented using a graded symmetric tensor
construction or an equivalent algebraic evaluation map. A linear moment space
alone does not automatically represent products of zeta coordinates.

## 6. Apéry / GP / AHVRPNT interfaces

Apéry arithmetic supplies the classical recurrence and the limit representing
(\zeta(3)). The GP measure already has total mass (\zeta(3)); no arbitrary
Apéry weight should be inserted into it.

The AHVRPNT resonance identity, as recorded in the existing project context,
is a candidate source of a spectral Gram pairing. The secondgen obligation is
to define the exact coefficient space, averaging functionals, domains,
normalizations, and limiting hypotheses, then prove a polarized identity
matching the GP Gram form. An isometry on a finite span does not by itself
give surjectivity, reconstruction, or transport of polynomial evaluation.

QQRH is an explicit assumption/provider until its precise statement and
faithful-nullspace consequence are imported and proved. Positivity of the GP
Gram form is already elementary and must not be attributed to QQRH.

## 7. Checkpoint dependency status

| Endpoint | Current PreLean status |
|---|---|
| GP discrete moment identity | Exact derivation available |
| Apéry total-mass normalization | Exact identity; classical Apéry limit separate |
| GP Gram positive semidefiniteness | Exact derivation available |
| Strict Gram nondegeneracy | WX |
| FDSP2 functional hypertranscendence | Existing parent endpoint; scope/evidence must be source-bound |
| FDSP2 boundary specialization | WX |
| Numerical specialization transfer | WX |
| P_ADMISSION definitions | Design specified; Lean interface not yet assembled |
| P_COHERENCE | WX |
| AHVRPNT Gram intertwining | WX |
| QQRH faithful closure | CX/provider until exact import and proof |
| KING/Royal Court rank transfer | WX for this target |
| UNIVERSAL_P_REALIZATION | Downstream target |
| GLOBAL_P_CLOSURE | Downstream target |

## 8. Required PreLean exit criteria

PreLean is not admissible for native submission until:

1. Exact parent imports and declaration signatures are verified at one pinned
   repository commit.
2. The FDSP2 coefficient indexing and boundary evaluation are reconciled.
3. The (t=0) boundary theorem is proved independently of the positive-(t)
   Jet theorem, or the target is reformulated to avoid that specialization.
4. The relation ideal and P-functional are defined without assuming the
   desired independence.
5. The GP Gram theorem is stated as positive semidefinite unless strictness is
   separately proved.
6. The AHVRPNT pairing and evaluation-functional transport are stated with
   exact hypotheses.
7. CX assumptions, WX obligations, and imported evidence are explicit.
8. The proposed Lean module graph is acyclic and every import is available
   under the selected package configuration.

## 9. Evidence boundary

This document is static mathematical and source preparation only. No Lean,
Lake, kernel audit, local compilation, worker submission, or proof
certification was performed. Prepared source is not verified proof.


## CORRECTION — FDSP2 boundary evaluation identity

Inspection of the exact parent source `Spine/Mixed.lean` shows that
`mixed_eval` accepts arbitrary complex (t), not only positive (t).
Together with `weight_iteratedDeriv_zero` from `Spine/Weight.lean), this
gives the on-paper boundary coefficient identity
[
 \partial_s^m\partial_t^\ell F_{A_c}(3,0)
 =\ell!\,\operatorname{coeff}(b,c,\ell)\,
   \zeta^{(m)}(2\ell+3).
]
The complete derivation and formalization interface are recorded in
`FDSP2_BOUNDARY_JET_DERIVATION.md`.

This removes the need for a separate analytic continuation merely to evaluate
the mixed derivative at (t=0). It does **not** extend the public FDSP2
hypertranscendence theorem to (t=0): the `Jet` structure in
`Spine/Labels.lean` still requires (t>0). Functional independence to
numerical boundary-value independence remains an unresolved specialization
transfer problem.

Accordingly, WX-01 is now interpreted as the **boundary coefficient-to-zeta-derivative
identification and numerical specialization/independence transfer**, not the coefficient evaluation
identity. No evidence promotion is made.


## Parent FDSP2 evidence reconciliation

A source-level evidence discrepancy was observed during inspection:
- the parent FDSP2 README records an R4 native work pass for verified source
  revision `c82cc4f4`;
- the current parent `main.lean` header still says that the source candidate
  has not been submitted to a worker.

These statements may refer to different revisions. Before secondgen imports
or relies on the parent endpoint as an AX, bind the exact current source commit
to the historical request and verify that the theorem declarations and full
dependency closure match. Until reconciled, secondgen treats the parent
functional endpoint as an imported source candidate with separately recorded
historical work evidence, not as an unqualified current-revision certification.


CORRECTION — CANONICAL GP GRAM NORMALIZATION
--------------------------------------------

The finite GP Gram source has been aligned with the Apéry-normalized measure
rather than the earlier unweighted l2 feature convention.

Atomic weight:
  w_n = (n+1)^(-3).

Feature:
  phi_(k,m)(n) = (-log(n+1))^m / (n+1)^(2k).

Moment:
  sum_n w_n phi_(k,m)(n)
    = sum_n (-log(n+1))^m / (n+1)^(2k+3)
    = zeta^(m)(2k+3).

Gram entry:
  sum_n w_n phi_(k,m)(n) phi_(l,r)(n)
    = (-1)^(m+r) zeta^(m+r)(2k+2l+3).

This replaces the previous +6 Gram exponent, which belonged to a different
unweighted l2 feature embedding and was inconsistent with the canonical
Apéry-normalized GP measure. The finite code now uses the weighted measure
directly. The infinite moment and zeta-derivative passage remains unformalized.

Remaining WX endpoints: 9


The canonical finite source uses the negative-log feature
`(-log(n+1))^m/(n+1)^(2k)` with atomic weight `(n+1)^(-3)`.
This convention makes the moment and Gram identities equal to the
corresponding zeta derivatives without an extra sign.
