# secondgen — PreLean audit

**Project:** APERY_AHVR_GRAM_PFA  
**Mode:** PreLean / static source and mathematical preparation  
**Branch:** main  
**Toolchain candidate:** Lean 4.33.0  
**Status:** source scaffold present; no secondgen build or kernel check

## 1. Objective

The convergence node is `P_ADMISSION`. The next checkpoints are
`P_COHERENCE`, `UNIVERSAL_P_REALIZATION`, and `GLOBAL_P_CLOSURE`.

PreLean identifies the actual definitions, source dependencies, proof
obligations and import graph before native worker submission. No source
candidate is treated as verified merely because it has been published.

## 2. Current source modules

| Module | Scope | Current status |
|---|---|---|
| `Spine/Arithmetic/GPFiniteGram.lean` | Apéry-normalized finite GP weights, features, finite moments and Gram forms | Source candidate; finite sum-of-squares PSD and symmetry declarations |
| `Spine/Arithmetic/AperyAnchor.lean` | Exact integer Apéry sequence and rational cubic-harmonic companion | Source candidate; initial values |
| `Spine/Admission/PFunctional.lean` | Finite polynomial evaluation, relation ideal, evaluated gradient and tangent P-functional | Definitions only |
| `Spine/FDSP/SourceAdapter.lean` | Narrow adapter to parent FDSP₂ hypertranscendence and continuum-dilation theorem | Source adapter; parent revision evidence must be reconciled |
| `Spine/FDSP/BoundaryJetCoefficients.lean` | Boundary coefficient representation at (t=0) using parent mixed evaluation | Source candidate; numerical specialization independence not included |

The package scaffold is `secondgen/lakefile.toml`, pinned to Lean 4.33.0
and requiring the existing `IrrationalityOperator` package. It is opt-in
relative to the repository's existing project targets. No Lake resolution
or build has been run.

## 3. Exact GP moment construction

For (N\geq1), put
[
 t_N=N^{-2},\qquad x_N=\log N,\qquad w_N=N^{-3}.
]
Define
[
 \mu_{GP}=\sum_{N\geq1}w_N\delta_{(t_N,x_N)},\qquad
 \phi_{k,m}(N)=N^{-2k}(-\log N)^m.
]
Then
[
 \int t^k(-x)^m\,d\mu_{GP}
 =\sum_{N\geq1}\frac{(-\log N)^m}{N^{2k+3}}
 =\zeta^{(m)}(2k+3).
]
Its total mass is (zeta(3)), so the normalized measure is a probability
measure. The Apéry recurrence/limit is a separate arithmetic representation
of this same normalization; no arbitrary Apéry weight is inserted.

The Gram entries are
[
 K_{(k,m),(\ell,r)}
 =\sum_{N\geq1}N^{-3}\phi_{k,m}(N)\phi_{\ell,r}(N)
 =\zeta^{(m+r)}(2k+2\ell+3).
]
Every finite Gram quadratic is a sum of nonnegative weighted squares.

## 4. !! Strict GP Gram result — complete on paper

The proof in `GP_STRICT_GRAM_DERIVATION.md` establishes:

1. For every finite index set (I), the feature sequences
   (N\mapsto N^{-2k}(-\log N)^m) are linearly independent.
2. Therefore every finite principal submatrix of the limiting GP Gram kernel
   is strictly positive definite.
3. For each fixed finite (I), finite truncation Gram matrices have full rank
   for all sufficiently large cutoffs.

The key argument groups a hypothetical sequence relation as
[
 \sum_k N^{-2k}P_k(\log N)=0,
]
chooses the least (k) with (P_k\ne0), multiplies by (N^{2k}), and lets
(N\to\infty). All higher-(k) terms vanish, forcing a nonzero polynomial
in (log N) to tend to zero, which is impossible.

**Evidence:** BX on paper; Lean formalization and worker verification pending.
This is strictness of the GP feature Gram kernel, not algebraic independence
of the numerical zeta coordinates.

## 5. FDSP₂ boundary and functional scopes

The parent FDSP₂ source defines the deformed Dirichlet family and proves
functional/germ algebraic independence over its stated coefficient field.
The parent README records an R4 native work pass at source revision
`c82cc4f4`, while the current `main.lean` header still describes a source
candidate not submitted to a worker. These may refer to different revisions.
Bind the exact current source and dependency closure to the historical receipt
before promoting the current parent revision.

The parent `mixed_eval` identity accepts arbitrary complex (t), and
`weight_iteratedDeriv_zero` supplies the Taylor coefficient at (t=0).
Thus the boundary Dirichlet coefficient formula can be derived directly in
the right half-plane:
[
 \partial_s^m\partial_t^\ell F_{A_c}(3,0)
 =\ell!\,a_\ell\zeta^{(m)}(2\ell+3).
]
See `FDSP2_BOUNDARY_JET_DERIVATION.md`.

This coefficient identity does not extend the public FDSP₂
hypertranscendence theorem to (t=0). The public Jet labels use (t>0).
Functional independence at positive parameters does not automatically imply
algebraic independence of numerical boundary values. The boundary
specialization/independence transfer remains WX.

## 6. P-functional interface

For a finite coordinate set (I\subset\mathbb N\times\mathbb N), let
(P\in\mathbb Q[X_\alpha:\alpha\in I]), and let
(Z_\alpha=\zeta^{(m)}(2k+3)). Define
[
 \operatorname{ev}_Z(P)=P(Z),\qquad
 \mathcal I_I=\ker(\operatorname{ev}_Z).
]
For (P\in\mathcal I_I), define
[
 \mathfrak P_P(h)
 =\sum_{\alpha\in I}
   (\partial_{X_\alpha}P)(Z)h_\alpha.
]

The Lean source currently defines the evaluation homomorphism, its kernel,
the evaluated formal partial derivative and a finite tangent functional.
It does not prove that the relation ideal is zero or that the functional
separates all admissible tangent directions. Polynomial products require a
graded symmetric tensor construction or equivalent multiplicative
evaluation; they are not represented by the linear moment space alone.

## 7. Master-register integration

The uploaded 48-entry `master.txt` is classified in
`MASTER_TXT_PRELEAN_AUDIT.md`. Direct candidate providers include A02
(Apéry ζ(3)), A06–A12 (FDSP₂), A16 (von Mangoldt), A25–A27
(Fourier/HVR), A32–A34 (moment pencil, derivative-matrix factorization,
Carleman), and A39–A47 (finite-slope QQRH/angular-region statements).

All 48 declarations in that register are Lean `axiom` declarations.
A-Tier labels in the register do not convert those declarations into proof
terms. Reuse separate theorem packages when available; do not copy the full
register into secondgen as a proved foundation. In particular:
- A02 has a separate original Apéry–Beukers package on Lean 4.18, not
  automatically importable into Lean 4.33.
- A06–A12 should be consumed through the parent FDSP₂ source theorem package,
  with revision-specific evidence.
- A39–A47 provide finite-slope/region results, not cofinal QQRH or the
  secondgen Gram nullspace theorem.
- A05 is an RH/theta-zero equivalence criterion, not RH itself.

## 8. Current endpoint ledger

| Endpoint | Status |
|---|---|
| GP moment identity | Exact on paper |
| GP finite positive semidefinite form | Source proof candidate; finite matrix expansion theorem added, not compiled |
| GP strict Gram / eventual truncation rank | BX on paper; see GP_STRICT_GRAM_DERIVATION.md |
| Apéry finite arithmetic definitions | Source candidate |
| Apéry ζ(3) theorem adapter | WX: Lean 4.18/4.33 bridge |
| FDSP₂ parent functional theorem | Existing source; revision/evidence reconciliation |
| FDSP₂ boundary coefficient identity | On-paper derivation; Lean adapter candidate |
| Boundary numerical independence transfer | WX |
| P-functional finite definitions | Source candidate |
| AHVRPNT polarized Gram intertwiner | WX |
| Polynomial evaluation transport | WX |
| QQRH faithful-nullspace bridge | WX |
| KING/Royal Court rank transfer | WX |
| GP mixed-moment measure determinacy | BX on paper; see GP_MOMENT_DETERMINACY.md |
| FDSP boundary product tangent separation | BX-10 on paper; Lean formalization pending |
| Global P-closure | WX |

## 9. Next PreLean tasks

1. Formalize the strict Gram proof, starting with logarithmic-polynomial
   decay and the least-exponent argument.
2. Prove the finite Gram expansion in `GPFiniteGram.lean`.
3. Establish infinite moment convergence and identify the sums with zeta
   derivatives.
4. Reconcile the FDSP₂ parent source revision and dependency receipt.
5. Formalize the boundary coefficient adapter and the zeta-series
   identification separately from numerical independence transfer.
6. Specify the exact AHVRPNT coefficient space and averaging functional
   before writing an intertwiner.
7. Keep QQRH, KING and Royal Court as scoped providers with explicit
   hypotheses.

## 10. Evidence boundary

PreLean is static source preparation. No secondgen Lean/Lake build, kernel
audit, worker submission, or final certification has been performed.
Prepared code is not verified proof.

## 11. New GP reconstruction derivation

`GP_MOMENT_DETERMINACY.md` establishes a stronger result than Gram
positivity. It proves a factorial upper bound for the even moments of the
log-coordinate marginal, obtains Carleman determinacy for every
t-weighted marginal using (0\leq t\leq1), and then uses Hausdorff
determinacy on each compact fibre to recover the full joint measure.

Thus the mixed GP moments uniquely determine (mu_{GP}) among finite
positive measures on ([0,1]\times[0,\infty)). This is a BX-level
on-paper reconstruction result. It does not yet identify an AHVRPNT measure;
the latter must first be shown to exist on the same domain and have the same
mixed moments.

## 12. GP-to-zeta and P-functional formalization interfaces

`GP_ZETA_LSERIES_BRIDGE.md` records the source-inspected Mathlib route:
`riemannZeta` agrees with the constant-coefficient L-series on
`Re(s)>1), and `LSeries_iteratedDeriv` identifies its derivatives with
the negative-log coefficient rows. This supplies the precise formal bridge
from GP moments to zeta derivatives and from the FDSP2 boundary coefficient
series to the target coordinates.

`P_ADMISSION_DIRECTIONAL_DERIVATIVE.md` identifies the finite
P-functional with the derivative of polynomial evaluation along
(Z+\varepsilon h). The source interface now constrains the polynomial to
its finite coordinate set through `SupportedOn I`.

## CI packaging correction

The Lake package now isolates three build layers:
- `SecondgenPreLean`: GPFiniteGram, AperyAnchor and PFunctional; default.
- `SecondgenAdmissionNode`: PAdmissionNode; opt-in after C1/C3.
- `SecondgenFDSP`: boundary and source adapters; opt-in after parent source
  reconciliation.

The `gramPairing` definition required by PAdmissionNode has been restored
to GPFiniteGram. This corrects the missing declaration without reintroducing
the deferred symmetry proof.


## 13. FDSP tangent-separation reduction

`FDSP_TANGENT_SEPARATION_CRITERION.md` closes the abstract finite
linear-algebra step. For a finite parameter slice with Jacobian
(J:K^d\to K^I) and a nonzero minimal-relation gradient (g), a detected
P-response exists exactly when (J^Tg\ne0). Full row rank is sufficient,
and can be certified by one nonzero maximal minor.

This is BX as a conditional criterion. It does not show that the actual
FDSP2 parameterization has such a finite slice or minor. That explicit
source-dependent rank certificate remains WX.


## 14. Explicit FDSP2 boundary tangent separation

`FDSP_BOUNDARY_PRODUCT_JACOBIAN.md` constructs, for every finite coordinate
set (I), a product deformation with one independent dilation variable per
coordinate. Its boundary value is the GP arithmetic coordinate vector, and
its Jacobian is diagonal with entries
[
 (k+1)\frac{a_{k+1}}{a_k}\zeta^{(m)}(2k+5)\ne0.
]
Thus the boundary Jacobian has full rank. Combining with
`P_MINIMAL_RELATION_GRADIENT` gives an explicit tangent direction on which
every minimal nonzero relation's P-functional is nonzero.

This closes the abstract finite tangent-separation/rank obligation on paper
(BX-10). It does not transfer positive-dilation function-germ
hypertranscendence to numerical boundary values, and does not prove that a
numerical relation persists along the deformation. WX-01 remains open.
# secondgen — PreLean audit

**Project:** APERY_AHVR_GRAM_PFA  
**Mode:** PreLean / static source and mathematical preparation  
**Branch:** main  
**Toolchain candidate:** Lean 4.33.0  
**Status:** source scaffold present; no secondgen build or kernel check

## 1. Objective

The convergence node is `P_ADMISSION`. The next checkpoints are
`P_COHERENCE`, `UNIVERSAL_P_REALIZATION`, and `GLOBAL_P_CLOSURE`.

PreLean identifies the actual definitions, source dependencies, proof
obligations and import graph before native worker submission. No source
candidate is treated as verified merely because it has been published.

## 2. Current source modules

| Module | Scope | Current status |
|---|---|---|
| `Spine/Arithmetic/GPFiniteGram.lean` | Apéry-normalized finite GP weights, features, finite moments and Gram forms | Source candidate; finite sum-of-squares PSD and symmetry declarations |
| `Spine/Arithmetic/AperyAnchor.lean` | Exact integer Apéry sequence and rational cubic-harmonic companion | Source candidate; initial values |
| `Spine/Admission/PFunctional.lean` | Finite polynomial evaluation, relation ideal, evaluated gradient and tangent P-functional | Definitions only |
| `Spine/FDSP/SourceAdapter.lean` | Narrow adapter to parent FDSP₂ hypertranscendence and continuum-dilation theorem | Source adapter; parent revision evidence must be reconciled |
| `Spine/FDSP/BoundaryJetCoefficients.lean` | Boundary coefficient representation at (t=0) using parent mixed evaluation | Source candidate; numerical specialization independence not included |

The package scaffold is `secondgen/lakefile.toml`, pinned to Lean 4.33.0
and requiring the existing `IrrationalityOperator` package. It is opt-in
relative to the repository's existing project targets. No Lake resolution
or build has been run.

## 3. Exact GP moment construction

For (N\geq1), put
[
 t_N=N^{-2},\qquad x_N=\log N,\qquad w_N=N^{-3}.
]
Define
[
 \mu_{GP}=\sum_{N\geq1}w_N\delta_{(t_N,x_N)},\qquad
 \phi_{k,m}(N)=N^{-2k}(-\log N)^m.
]
Then
[
 \int t^k(-x)^m\,d\mu_{GP}
 =\sum_{N\geq1}\frac{(-\log N)^m}{N^{2k+3}}
 =\zeta^{(m)}(2k+3).
]
Its total mass is (zeta(3)), so the normalized measure is a probability
measure. The Apéry recurrence/limit is a separate arithmetic representation
of this same normalization; no arbitrary Apéry weight is inserted.

The Gram entries are
[
 K_{(k,m),(\ell,r)}
 =\sum_{N\geq1}N^{-3}\phi_{k,m}(N)\phi_{\ell,r}(N)
 =\zeta^{(m+r)}(2k+2\ell+3).
]
Every finite Gram quadratic is a sum of nonnegative weighted squares.

## 4. !! Strict GP Gram result — complete on paper

The proof in `GP_STRICT_GRAM_DERIVATION.md` establishes:

1. For every finite index set (I), the feature sequences
   (N\mapsto N^{-2k}(-\log N)^m) are linearly independent.
2. Therefore every finite principal submatrix of the limiting GP Gram kernel
   is strictly positive definite.
3. For each fixed finite (I), finite truncation Gram matrices have full rank
   for all sufficiently large cutoffs.

The key argument groups a hypothetical sequence relation as
[
 \sum_k N^{-2k}P_k(\log N)=0,
]
chooses the least (k) with (P_k\ne0), multiplies by (N^{2k}), and lets
(N\to\infty). All higher-(k) terms vanish, forcing a nonzero polynomial
in (log N) to tend to zero, which is impossible.

**Evidence:** BX on paper; Lean formalization and worker verification pending.
This is strictness of the GP feature Gram kernel, not algebraic independence
of the numerical zeta coordinates.

## 5. FDSP₂ boundary and functional scopes

The parent FDSP₂ source defines the deformed Dirichlet family and proves
functional/germ algebraic independence over its stated coefficient field.
The parent README records an R4 native work pass at source revision
`c82cc4f4`, while the current `main.lean` header still describes a source
candidate not submitted to a worker. These may refer to different revisions.
Bind the exact current source and dependency closure to the historical receipt
before promoting the current parent revision.

The parent `mixed_eval` identity accepts arbitrary complex (t), and
`weight_iteratedDeriv_zero` supplies the Taylor coefficient at (t=0).
Thus the boundary Dirichlet coefficient formula can be derived directly in
the right half-plane:
[
 \partial_s^m\partial_t^\ell F_{A_c}(3,0)
 =\ell!\,a_\ell\zeta^{(m)}(2\ell+3).
]
See `FDSP2_BOUNDARY_JET_DERIVATION.md`.

This coefficient identity does not extend the public FDSP₂
hypertranscendence theorem to (t=0). The public Jet labels use (t>0).
Functional independence at positive parameters does not automatically imply
algebraic independence of numerical boundary values. The boundary
specialization/independence transfer remains WX.

## 6. P-functional interface

For a finite coordinate set (I\subset\mathbb N\times\mathbb N), let
(P\in\mathbb Q[X_\alpha:\alpha\in I]), and let
(Z_\alpha=\zeta^{(m)}(2k+3)). Define
[
 \operatorname{ev}_Z(P)=P(Z),\qquad
 \mathcal I_I=\ker(\operatorname{ev}_Z).
]
For (P\in\mathcal I_I), define
[
 \mathfrak P_P(h)
 =\sum_{\alpha\in I}
   (\partial_{X_\alpha}P)(Z)h_\alpha.
]

The Lean source currently defines the evaluation homomorphism, its kernel,
the evaluated formal partial derivative and a finite tangent functional.
It does not prove that the relation ideal is zero or that the functional
separates all admissible tangent directions. Polynomial products require a
graded symmetric tensor construction or equivalent multiplicative
evaluation; they are not represented by the linear moment space alone.

## 7. Master-register integration

The uploaded 48-entry `master.txt` is classified in
`MASTER_TXT_PRELEAN_AUDIT.md`. Direct candidate providers include A02
(Apéry ζ(3)), A06–A12 (FDSP₂), A16 (von Mangoldt), A25–A27
(Fourier/HVR), A32–A34 (moment pencil, derivative-matrix factorization,
Carleman), and A39–A47 (finite-slope QQRH/angular-region statements).

All 48 declarations in that register are Lean `axiom` declarations.
A-Tier labels in the register do not convert those declarations into proof
terms. Reuse separate theorem packages when available; do not copy the full
register into secondgen as a proved foundation. In particular:
- A02 has a separate original Apéry–Beukers package on Lean 4.18, not
  automatically importable into Lean 4.33.
- A06–A12 should be consumed through the parent FDSP₂ source theorem package,
  with revision-specific evidence.
- A39–A47 provide finite-slope/region results, not cofinal QQRH or the
  secondgen Gram nullspace theorem.
- A05 is an RH/theta-zero equivalence criterion, not RH itself.

## 8. Current endpoint ledger

| Endpoint | Status |
|---|---|
| GP moment identity | Exact on paper |
| GP finite positive semidefinite form | Source proof candidate; finite matrix expansion theorem added, not compiled |
| GP strict Gram / eventual truncation rank | BX on paper; see GP_STRICT_GRAM_DERIVATION.md |
| Apéry finite arithmetic definitions | Source candidate |
| Apéry ζ(3) theorem adapter | WX: Lean 4.18/4.33 bridge |
| FDSP₂ parent functional theorem | Existing source; revision/evidence reconciliation |
| FDSP₂ boundary coefficient identity | On-paper derivation; Lean adapter candidate |
| Boundary numerical independence transfer | WX |
| P-functional finite definitions | Source candidate |
| AHVRPNT polarized Gram intertwiner | WX |
| Polynomial evaluation transport | WX |
| QQRH faithful-nullspace bridge | WX |
| KING/Royal Court rank transfer | WX |
| GP mixed-moment measure determinacy | BX on paper; see GP_MOMENT_DETERMINACY.md |
| FDSP boundary product tangent separation | BX-10 on paper; Lean formalization pending |
| Global P-closure | WX |

## 9. Next PreLean tasks

1. Formalize the strict Gram proof, starting with logarithmic-polynomial
   decay and the least-exponent argument.
2. Prove the finite Gram expansion in `GPFiniteGram.lean`.
3. Establish infinite moment convergence and identify the sums with zeta
   derivatives.
4. Reconcile the FDSP₂ parent source revision and dependency receipt.
5. Formalize the boundary coefficient adapter and the zeta-series
   identification separately from numerical independence transfer.
6. Specify the exact AHVRPNT coefficient space and averaging functional
   before writing an intertwiner.
7. Keep QQRH, KING and Royal Court as scoped providers with explicit
   hypotheses.

## 10. Evidence boundary

PreLean is static source preparation. No secondgen Lean/Lake build, kernel
audit, worker submission, or final certification has been performed.
Prepared code is not verified proof.

## 11. New GP reconstruction derivation

`GP_MOMENT_DETERMINACY.md` establishes a stronger result than Gram
positivity. It proves a factorial upper bound for the even moments of the
log-coordinate marginal, obtains Carleman determinacy for every
t-weighted marginal using (0\leq t\leq1), and then uses Hausdorff
determinacy on each compact fibre to recover the full joint measure.

Thus the mixed GP moments uniquely determine (mu_{GP}) among finite
positive measures on ([0,1]\times[0,\infty)). This is a BX-level
on-paper reconstruction result. It does not yet identify an AHVRPNT measure;
the latter must first be shown to exist on the same domain and have the same
mixed moments.

## 12. GP-to-zeta and P-functional formalization interfaces

`GP_ZETA_LSERIES_BRIDGE.md` records the source-inspected Mathlib route:
`riemannZeta` agrees with the constant-coefficient L-series on
`Re(s)>1), and `LSeries_iteratedDeriv` identifies its derivatives with
the negative-log coefficient rows. This supplies the precise formal bridge
from GP moments to zeta derivatives and from the FDSP2 boundary coefficient
series to the target coordinates.

`P_ADMISSION_DIRECTIONAL_DERIVATIVE.md` identifies the finite
P-functional with the derivative of polynomial evaluation along
(Z+\varepsilon h). The source interface now constrains the polynomial to
its finite coordinate set through `SupportedOn I`.

## CI packaging correction

The Lake package now isolates three build layers:
- `SecondgenPreLean`: GPFiniteGram, AperyAnchor and PFunctional; default.
- `SecondgenAdmissionNode`: PAdmissionNode; opt-in after C1/C3.
- `SecondgenFDSP`: boundary and source adapters; opt-in after parent source
  reconciliation.

The `gramPairing` definition required by PAdmissionNode has been restored
to GPFiniteGram. This corrects the missing declaration without reintroducing
the deferred symmetry proof.


## 13. FDSP tangent-separation reduction

`FDSP_TANGENT_SEPARATION_CRITERION.md` closes the abstract finite
linear-algebra step. For a finite parameter slice with Jacobian
(J:K^d\to K^I) and a nonzero minimal-relation gradient (g), a detected
P-response exists exactly when (J^Tg\ne0). Full row rank is sufficient,
and can be certified by one nonzero maximal minor.

This is BX as a conditional criterion. It does not show that the actual
FDSP2 parameterization has such a finite slice or minor. That explicit
source-dependent rank certificate remains WX.


## 14. Explicit FDSP2 boundary tangent separation

`FDSP_BOUNDARY_PRODUCT_JACOBIAN.md` constructs, for every finite coordinate
set (I), a product deformation with one independent dilation variable per
coordinate. Its boundary value is the GP arithmetic coordinate vector, and
its Jacobian is diagonal with entries
[
 (k+1)\frac{a_{k+1}}{a_k}\zeta^{(m)}(2k+5)\ne0.
]
Thus the boundary Jacobian has full rank. Combining with
`P_MINIMAL_RELATION_GRADIENT` gives an explicit tangent direction on which
every minimal nonzero relation's P-functional is nonzero.

This closes the abstract finite tangent-separation/rank obligation on paper
(BX-10). It does not transfer positive-dilation function-germ
hypertranscendence to numerical boundary values, and does not prove that a
numerical relation persists along the deformation. WX-01 remains open.


## 15. Boundary transversality is not relation elimination

`P_RELATION_PERSISTENCE_OBSTRUCTION.md` records the counterexample
(f(t)=t): the analytic germ is algebraically independent over
(mathbb C), but its boundary value (f(0)=0) satisfies a polynomial
relation and has nonzero derivative. Thus the FDSP boundary product
Jacobian proves transverse detection of a hypothetical relation, not its
impossibility.

WX-01 specifically requires a lift of every numerical boundary relation to
a nonzero polynomial relation among the parent FDSP function/germ generators,
or an independently proved persistence identity. Neither follows from
function-germ independence or the Jacobian calculation alone.


## 17. Correction — native FDSP parameter count

The parent FDSP2 family currently has one shared dilation variable. For a
finite coordinate tuple, the simultaneous map therefore has a Jacobian with
one column and rank at most one. The diagonal full-rank map in
`FDSP_BOUNDARY_PRODUCT_JACOBIAN.md` is a product of independent
coordinatewise copies; it is not yet a native FDSP deformation.

The abstract product-map calculation remains valid, but native
FDSP tangent separation is WX-06 until a multi-parameter closure theorem
or another admissible full-rank family is proved. See
`FDSP_SHARED_PARAMETER_RANK_OBSTRUCTION.md`.


## 18. Shared-parameter osculating P-functional

`FDSP_OSCULATING_P_FUNCTIONAL.md` derives the analytic scalar composition
(Q_P(t)=P(\Psi_I(t))) for the native one-parameter FDSP curve. It gives
the first and second responses, the all-order boundary coordinate jet
formula
[
G_{k,m}^{(q)}(0)=
\frac{(k+q)!}{k!}\frac{a_{k+q}}{a_k}
\zeta^{(m)}(2k+2q+3),
]
and the exact dichotomy: either a first nonzero finite-order osculating
response exists, or the relation persists identically along the analytic
curve near zero.

This is BX-12 on paper as an analytic composition/dichotomy theorem with
source-grounded jet coefficients. It does not decide which branch occurs
for the actual arithmetic relation ideal. In particular it does not close
WX-01 (numerical relation lift) or WX-06 (first-order native tangent
separation for every relation gradient).

Formalization plan:
1. prove the all-order normalized boundary jet from parent mixed_eval and
   weight_iteratedDeriv_zero;
2. define the finite polynomial composition Q_P;
3. prove the first and second derivative formulas;
4. formalize the analytic zero-order dichotomy via Taylor coefficients.
