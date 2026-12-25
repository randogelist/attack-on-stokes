import Mo152672.Spine.S04j_AutomaticFirstOrderInputs
import Mo152672.Spine.S04c_FirstOrderWeakProduct
import Mo152672.Spine.S04d_CutoffTestSupport

/-!
# S04k — first-order weak localization from the frozen InWkpLoc endpoint

This composes the proved first-order weak product identity with the
automatic integrability and support adapters. The compact support of χ
is contained in a compact K ⊆ Ω. The test φ is compactly supported.
No coefficient-L-infinity or product-integrability assumptions are
added to the theorem.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open MeasureTheory
open scoped ENNReal ContDiff

variable {d : ℕ}
abbrev EucS04k (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- First-order weak localization for local Sobolev data. -/
theorem firstOrderWeakLocalization_of_InWkpLoc
    {Ω : Set (EucS04k d)} {k : ℕ} {p : ℝ≥0∞}
    {u : EucS04k d → ℝ}
    {D : (Fin d → ℕ) → EucS04k d → ℝ}
    (hSob : InWkpLoc Ω k p u D)
    (hk : 1 ≤ k) (hp : 1 ≤ p)
    {K : Set (EucS04k d)}
    (hKcompact : IsCompact K) (hKinside : K ⊆ Ω)
    {χ φ : EucS04k d → ℝ}
    (hχ : HasCompactSupport χ) (hχsmooth : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ K)
    (hφ : ContDiff ℝ ∞ φ) (hφcompact : HasCompactSupport φ)
    (i : Fin d) :
    ∫ x, ((partialDeriv i χ x * u x) +
        χ x * D (Pi.single i 1) x) * φ x =
      -∫ x, u x * (χ x * partialDeriv i φ x) := by
  have hweak : HasWeakPartial Ω u (D (Pi.single i 1)) (Pi.single i 1) :=
    (hSob.2 (Pi.single i 1) (by simp [hk])).1
  have hint := firstOrderWeakProduct_integrability_auto
    hSob hk hp hKcompact hKinside hχ hχsmooth hχK hφ i
  have hψcompact : HasCompactSupport (fun x => χ x * φ x) :=
    cutoff_mul_test_hasCompactSupport hχ
  have hψinside : tsupport (fun x => χ x * φ x) ⊆ Ω :=
    cutoff_mul_test_support_inside (hχK.trans hKinside) χ φ
  exact firstOrderWeakProduct i hweak (by simp)
    hχsmooth hφ hψcompact hψinside hint.1 hint.2.1 hint.2.2

end OMA.S_mo_152672.Spine
