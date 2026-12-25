import Mo152672.Spine.S04g_CutoffDerivativeLp
import Mo152672.Spine.S04d_CutoffTestSupport

/-!
# S04i — automatic coefficient bounds and product supports

For a compactly supported smooth cutoff χ and compactly supported smooth
test φ, all three coefficients in S04c are continuous and compactly
supported. Hence they belong to L-infinity on finite-measure regions.
The products containing u or D also have support contained in supp χ.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open MeasureTheory
open scoped ContDiff ENNReal

variable {d : ℕ}
abbrev EucS04i (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Continuous compactly supported scalar functions belong to L-infinity
on every finite-measure space over the same domain. -/
theorem continuous_compact_memLp_top
    {μ : Measure (EucS04i d)} [IsFiniteMeasure μ]
    {f : EucS04i d → ℝ}
    (hf : Continuous f) (hcompact : HasCompactSupport f) :
    MemLp f ∞ μ := by
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hf
  exact continuous_memLp_top_of_bound hf (max C 0)
    (fun x => (hC x).trans (le_max_left _ _))

/-- The coefficient of the cutoff derivative in the first-order product
identity is in L-infinity. -/
theorem cutoffDerivative_test_memLp_top
    {μ : Measure (EucS04i d)} [IsFiniteMeasure μ]
    {χ φ : EucS04i d → ℝ}
    (hχ : HasCompactSupport χ) (hχsmooth : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    MemLp (fun x => partialDeriv i χ x * φ x) ∞ μ := by
  have hdcont : Continuous (partialDeriv i χ) :=
    ((hχsmooth.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdcompact : HasCompactSupport (partialDeriv i χ) :=
    partialDeriv_cutoff_hasCompactSupport hχ hχsmooth i
  have hprodcont : Continuous (fun x => partialDeriv i χ x * φ x) :=
    hdcont.mul hφ.continuous
  have hprodcompact : HasCompactSupport (fun x => partialDeriv i χ x * φ x) :=
    hdcompact.mul_right
  exact continuous_compact_memLp_top hprodcont hprodcompact

/-- The coefficient of the test derivative is in L-infinity. -/
theorem cutoff_testDerivative_memLp_top
    {μ : Measure (EucS04i d)} [IsFiniteMeasure μ]
    {χ φ : EucS04i d → ℝ}
    (hχ : HasCompactSupport χ) (hχsmooth : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    MemLp (fun x => χ x * partialDeriv i φ x) ∞ μ := by
  have hdcont : Continuous (partialDeriv i φ) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hprodcont : Continuous (fun x => χ x * partialDeriv i φ x) :=
    hχsmooth.continuous.mul hdcont
  have hprodcompact : HasCompactSupport (fun x => χ x * partialDeriv i φ x) :=
    hχ.mul_right
  exact continuous_compact_memLp_top hprodcont hprodcompact

/-- The undifferentiated cutoff-test coefficient is in L-infinity. -/
theorem cutoff_test_memLp_top
    {μ : Measure (EucS04i d)} [IsFiniteMeasure μ]
    {χ φ : EucS04i d → ℝ}
    (hχ : HasCompactSupport χ) (hχsmooth : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) :
    MemLp (fun x => χ x * φ x) ∞ μ := by
  exact continuous_compact_memLp_top
    (hχsmooth.continuous.mul hφ.continuous) hχ.mul_right

/-- Each weak-product integrand has support inside the closed support
of the cutoff. The derivative term uses the native theorem that
differentiation cannot enlarge topological support. -/
theorem cutoffProduct_integrand_support
    {χ φ u g : EucS04i d → ℝ} (i : Fin d) :
    Function.support (fun x => u x * (partialDeriv i χ x * φ x)) ⊆ tsupport χ ∧
    Function.support (fun x => u x * (χ x * partialDeriv i φ x)) ⊆ tsupport χ ∧
    Function.support (fun x => g x * (χ x * φ x)) ⊆ tsupport χ := by
  have hderiv : tsupport (partialDeriv i χ) ⊆ tsupport χ := by
    change tsupport (fderiv ℝ χ · (EuclideanSpace.single i (1 : ℝ))) ⊆ tsupport χ
    exact tsupport_fderiv_apply_subset ℝ _
  constructor
  · intro x hx
    by_contra hxχ
    change u x * (partialDeriv i χ x * φ x) ≠ 0 at hx
    have hzero : partialDeriv i χ x = 0 := by
      change fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ)) = 0
      exact congrArg
        (fun L : EucS04i d →L[ℝ] ℝ =>
          L (EuclideanSpace.single i (1 : ℝ)))
        (fderiv_of_notMem_tsupport ℝ hxχ)
    simp [hzero] at hx
  constructor
  · intro x hx
    by_contra hxχ
    change u x * (χ x * partialDeriv i φ x) ≠ 0 at hx
    have hnot : x ∉ Function.support χ :=
      fun hs => hxχ (subset_tsupport χ hs)
    have hzero : χ x = 0 := by
      simpa [Function.support] using hnot
    simp [hzero] at hx
  · intro x hx
    by_contra hxχ
    change g x * (χ x * φ x) ≠ 0 at hx
    have hnot : x ∉ Function.support χ :=
      fun hs => hxχ (subset_tsupport χ hs)
    have hzero : χ x = 0 := by
      simpa [Function.support] using hnot
    simp [hzero] at hx

end OMA.S_mo_152672.Spine
