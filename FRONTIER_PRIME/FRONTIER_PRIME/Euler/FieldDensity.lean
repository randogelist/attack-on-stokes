import FRONTIER_PRIME.Euler.MomentUniqueness
import FRONTIER_PRIME.Euler.ThetaKernel
import FRONTIER_PRIME.Euler.ThetaDensity
import FRONTIER_PRIME.Euler.ThetaReflection

/-! A scalar theta function for each field. Its measure is uniquely
determined by the Dirichlet series, independently of any zero law. -/
namespace FrontierPrime.Expanded
open MeasureTheory NumberField NumberField.InfinitePlace
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem idealGamma_density (K : Type) [Field K] [NumberField K]
    (r c : ℕ) (δ : ℝ) (hs : 0 < r + 2 * c) :
    idealGammaMeasure K r c δ =
      volume.withDensity (fun t => ENNReal.ofReal (thetaKernel K r c δ t)) := by
  have hm := thetaKernel_measurable K r c δ
  have hk := thetaKernel_nonneg K r c δ
  have hi := thetaKernel_moment K r c δ hs
  refine moment_unique (fun x hx => (idealGamma_spec K r c δ x hx).1)
    (fun x hx => (density_moment hm hk x (hi x hx).1).1) ?_
  intro x hx
  rw [(density_moment hm hk x (hi x hx).1).2]
  exact Complex.ofReal_injective
    ((idealGamma_spec K r c δ x hx).2.trans (hi x hx).2.symm)

noncomputable def fieldTheta (m n : ℕ) : ℝ → ℝ :=
  thetaKernel (KField m n) (rCount m n) (cCount m n) (logDiscK m n)

private theorem signature_pos (K : Type) [Field K] [NumberField K] :
    0 < nrRealPlaces K + 2 * nrComplexPlaces K := by
  rw [card_add_two_mul_card_eq_rank]
  exact Module.finrank_pos

theorem fieldMeasure_eq (m n : ℕ) :
    fieldMeasure m n = volume.withDensity (fun t => ENNReal.ofReal (fieldTheta m n t)) :=
  idealGamma_density _ _ _ _ (signature_pos (KField m n))

theorem fieldMeasure_atomless (m n : ℕ) (x : ℝ) : fieldMeasure m n {x} = 0 := by
  rw [fieldMeasure_eq]
  exact measure_singleton _

def ThetaTransform (m n : ℕ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 < t →
    fieldTheta m n (-t) = Real.exp t * fieldTheta m n t + a * (Real.exp t - 1)

theorem reflection_of_transform {m n : ℕ} (h : ThetaTransform m n) : ThetaReflection m n := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨a,ha,?_⟩
  rw [fieldMeasure_eq]
  exact reflection_of_density ha (thetaKernel_measurable _ _ _ _)
    (thetaKernel_nonneg _ _ _ _) he

end FrontierPrime.Expanded
