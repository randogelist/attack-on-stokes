import Mo152672.Spine.S04h_InWkpLocIntegrability
import Mo152672.Spine.S04i_AutomaticCutoffInputs

/-!
# S04j — first-order product integrability with automatic cutoff inputs

This theorem removes the manually supplied coefficient-L-infinity and
integrand-support hypotheses from S04h. The only geometric localization
input is a compact K containing the cutoff's topological support.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open MeasureTheory
open scoped ENNReal ContDiff

variable {d : ℕ}
abbrev EucS04j (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The three whole-space integrability inputs of S04c follow from
InWkpLoc and a compact smooth cutoff, with no separate coefficient or
product-support hypotheses. -/
theorem firstOrderWeakProduct_integrability_auto
    {Ω : Set (EucS04j d)} {k : ℕ} {p : ℝ≥0∞}
    {u : EucS04j d → ℝ}
    {D : (Fin d → ℕ) → EucS04j d → ℝ}
    (hSob : InWkpLoc Ω k p u D)
    (hk : 1 ≤ k) (hp : 1 ≤ p)
    {K : Set (EucS04j d)}
    (hKcompact : IsCompact K) (hKinside : K ⊆ Ω)
    {χ φ : EucS04j d → ℝ}
    (hχ : HasCompactSupport χ) (hχsmooth : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ K)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    Integrable (fun x => u x * (partialDeriv i χ x * φ x))
        (volume : Measure (EucS04j d)) ∧
    Integrable (fun x => u x * (χ x * partialDeriv i φ x))
        (volume : Measure (EucS04j d)) ∧
    Integrable (fun x => D (Pi.single i 1) x * (χ x * φ x))
        (volume : Measure (EucS04j d)) := by
  let μ : Measure (EucS04j d) := volume.restrict K
  have hμfinite : μ univ < ∞ := by
    change volume (univ ∩ K) < ∞
    simpa using hKcompact.measure_lt_top
  letI : IsFiniteMeasure μ := ⟨by simpa using hμfinite⟩
  have hcoeffA : MemLp (fun x => partialDeriv i χ x * φ x) ∞ μ :=
    cutoffDerivative_test_memLp_top hχ hχsmooth hφ i
  have hcoeffB : MemLp (fun x => χ x * partialDeriv i φ x) ∞ μ :=
    cutoff_testDerivative_memLp_top hχ hχsmooth hφ i
  have hcoeffC : MemLp (fun x => χ x * φ x) ∞ μ :=
    cutoff_test_memLp_top hχ hχsmooth hφ
  have hsupp := cutoffProduct_integrand_support
    (χ := χ) (φ := φ) (u := u) (g := D (Pi.single i 1)) i
  have hχsupport : Function.support χ ⊆ K :=
    Function.support_subset_tsupport.trans hχK
  have hresult := firstOrderWeakProduct_integrability_of_InWkpLoc
    hSob hk hp hKcompact hKinside i hcoeffA hcoeffB hcoeffC
    (hsupp.1.trans hχsupport)
    (hsupp.2.1.trans hχsupport)
    (hsupp.2.2.trans hχsupport)
  simpa [μ] using hresult

end OMA.S_mo_152672.Spine
