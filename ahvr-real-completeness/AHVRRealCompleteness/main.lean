import AHVRRealCompleteness.Spine.Landau

/-!
Static candidate for the real-completeness implication.
The arithmetic estimate is supplied by the existing RemoteAHVR dependency.
-/
namespace AHVRReal

open Filter MeasureTheory
open scoped Topology

theorem rh_of_cutLimits (cuts : CutLimits) : _root_.RiemannHypothesis :=
  RHNative.riemannHypothesis_of_zeroFreeRightStrip
    (RHNative.zeroFreeRightStrip_viaCuts cuts)

/-- The only explicit premise is sequential completeness of the real numbers. -/
theorem main (h : CX_COMPLETENESS_R) : _root_.RiemannHypothesis :=
  rh_of_cutLimits fun μ β _ hu => h (witness μ β) (witness_cauchy hu)

/-- The counterfactual witness has the specific form of a Laplace convergence cut. -/
theorem wx01 (hf : ¬ _root_.RiemannHypothesis) :
    ∃ (μ : Measure ℝ) (β : ℝ), 0 < β ∧ 2 + β ∈ upperBounds (bad μ β) ∧
      CauchySeq (witness μ β) ∧
      ¬ ∃ a : ℝ, Tendsto (witness μ β) atTop (𝓝 a) := by
  classical
  by_contra hn
  apply hf
  apply rh_of_cutLimits
  intro μ β hβ hu
  by_contra hlim
  exact hn ⟨μ, β, hβ, hu, witness_cauchy hu, hlim⟩

end AHVRReal
