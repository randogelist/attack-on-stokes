# Exploratory edge batch — UNCOMPILED

Source baseline: `16304b2c9ffc283a89dfb65761df4d5a3c6b3043`. All new Lean modules end in
`_uncompiled.lean`. This is preparation only. No local or native Lean/Lake
execution, axiom audit, native request, evidence promotion or project-goal
change. Existing roots, audit targets and Lake configuration are unchanged.

| Module | New mathematical edge | Explicit remaining input |
|---|---|---|
| SingularSeriesEdges_uncompiled | admissible -> positive local factors; summable deviations -> positive product; explicit twin local factors -> positive twin singular series | generic all-affine deviation estimate |
| OnePointDenseEdges_uncompiled | literal sharp reconstruction iff sharp lift; approximate countable tasks iff literal reconstruction | construction of approximate task family with eventual uniform control |
| ArithmeticMasterEdges_uncompiled | fixed-shift HL -> TPC; AHVR master iff four literal laws; four laws -> six challengers; V32 -> V31 public capstone | V32 must compile; all-affine positivity or summable deviations; public capstone still needs original provider/series |
| ScalarDefectEdges_uncompiled | countable convergence iff single bounded scalar defect tends to zero; three GP coordinates iff a single scalar limit | canonical providers and stripping for master equivalence; no vanishing principle |
| HerglotzBoundaryEdges_uncompiled | actual upper-half-plane limit -> BKQR via uniform boundary approximation; reverse via existing interpolation | existence and analytic validity of boundary-compatible series |
| SpectralTransportEdges_uncompiled | zero-line GP iff aligned Dedekind/Grand RH; Grand RH -> Ramanujan with exact transport | full alignment, complete zero presentation, HVR-Satake transport, unitary central character |
| EdgeBatchAudit_uncompiled | future aggregate audit | native E worker authorization and exact source result |

Four literal laws: Universal RH-plus, literal all-character sharp AHVRPNT,
all-affine Hardy–Littlewood, and Strong Goldbach. The direct AHVR equivalence
does not consume any countable presentation or Herglotz carrier. It is not a
proof of those laws.

The twin local formula targets factor(2)=2 and, for prime p>2,
factor(p)=1-1/(p-1)^2; nonprime factors are one. Bound deviation by 4/p^2.
This removes the separate twin singular-series positivity premise if the
module and its dependencies pass. It does not remove all-affine positivity.

Scalar defect:
    D_s(r) = sup_m min(1/(m+1), |trace(s,r,m)-target(s,m)|).
The aggregate D_Z+D_A+D_G is zero in the limit iff all three GP coordinates
converge. This uses clipping to control unbounded task values; it does not
claim a cross-sector vanishing transfer.

The one-point repair does not assert an exact enumeration of uncountably many
real-valued test functions. Its approximation interface is a new, explicit
analytic obligation. The boundary repair similarly does not assert an
interpolating Herglotz carrier exists.

Later exact module targets (native work checks only):
```text
+MasterPackage.SingularSeriesEdges_uncompiled:leanArts
+MasterPackage.OnePointDenseEdges_uncompiled:leanArts
+MasterPackage.ArithmeticMasterEdges_uncompiled:leanArts
+MasterPackage.ScalarDefectEdges_uncompiled:leanArts
+MasterPackage.HerglotzBoundaryEdges_uncompiled:leanArts
+MasterPackage.SpectralTransportEdges_uncompiled:leanArts
+MasterPackage.EdgeBatchAudit_uncompiled:leanArts
```
No result is claimed, including for the `#print axioms` commands in the audit
module. Imported source may contain research axioms; exact dependency audits
are pending. No new `axiom`, `sorry`, or `admit` declaration is inserted.

## Reconciled concurrent development

At 0feecb923436aa65034b17f8599b8082b35f879f, other source-only modules had been added independently,
including V34 affine singular-series convergence and RepairedFourSectorMaster.
The extra module `RepairedScalarMasterEdges_uncompiled.lean` integrates those
candidates with the scalar and boundary edges of this batch. The older
three-coordinate defect theorem keeps the original provider assumptions;
the repaired four-coordinate defect counts the actual one-point law instead
of assuming a sharp reconstruction endpoint.

New integrated path, still uncompiled:

    native affine convergence (V34 candidate)
    + approximate sharp task data + complete zero presentation
    -> repaired AHVR master iff one bounded four-sector scalar tends to zero
    -> six challengers
    + genuine local interpolating series and boundary compatibility
    -> exact equivalence with genuine upper-half-plane Herglotz convergence.

Additional target: `+MasterPackage.RepairedScalarMasterEdges_uncompiled:leanArts`.
The original V31 public closure remains a historical conditional interface;
it does not establish that its interpolation packet exists. The repaired
edge uses local tails instead. Its boundary approximation explicitly uses
interior points approaching the relevant real point. No canonical index or
existing module is modified. Independently prepared overlapping bridges are
retained for comparison; they are not counted as new proved mathematics.
