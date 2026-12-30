import Mo152672.Spine.S04c_FirstOrderWeakProduct

/-!
# S04d — cutoff-test support transport

These lemmas discharge the purely topological support obligations for
testing a local weak derivative against χφ. They do not assert integrability.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open scoped ContDiff

variable {d : ℕ}
abbrev EucS04d (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Multiplication by a compactly supported cutoff gives compact support. -/
theorem cutoff_mul_test_hasCompactSupport
    {χ φ : EucS04d d → ℝ}
    (hχ : HasCompactSupport χ) :
    HasCompactSupport (fun x => χ x * φ x) :=
  hχ.mul_right

/-- The support of the cutoff-test product remains inside the cutoff support. -/
theorem cutoff_mul_test_tsupport_subset
    (χ φ : EucS04d d → ℝ) :
    tsupport (fun x => χ x * φ x) ⊆ tsupport χ :=
  tsupport_mul_subset_left

/-- A cutoff supported in Ω makes every cutoff-test product admissible
for the original local weak derivative definition. -/
theorem cutoff_mul_test_support_inside
    {Ω : Set (EucS04d d)} {χ φ : EucS04d d → ℝ}
    (hχ : tsupport χ ⊆ Ω) :
    tsupport (fun x => χ x * φ x) ⊆ Ω :=
  (cutoff_mul_test_tsupport_subset χ φ).trans hχ

end OMA.S_mo_152672.Spine
