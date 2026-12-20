import FRONTIER_PRIME.Euler.CubeIntegral
import FRONTIER_PRIME.Euler.TorusLift

/-! Poisson summation in arbitrary finite dimension. Frequencies are
integer vectors. The coefficient uses the normalized torus character. -/
namespace FrontierPrime.Expanded
open MeasureTheory UnitAddTorus Filter
set_option autoImplicit false
noncomputable section

variable {d : Type} [Fintype d]

def torusPoint (x : d → ℝ) : UnitAddTorus d := fun i => (x i : UnitAddCircle)

private theorem torusPoint_add (x : d → ℝ) (n : d → ℤ) :
    torusPoint (x + fun i => (n i : ℝ)) = torusPoint x := by
  funext i
  have hp : Function.Periodic (fun t : ℝ => (t : UnitAddCircle)) 1 :=
    fun t => AddCircle.coe_add_period 1 t
  change ((x i + (n i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  simpa only [mul_one] using hp.int_mul (n i) (x i)

private theorem torusPoint_cont : Continuous (@torusPoint d) := by
  unfold torusPoint
  exact continuous_pi fun i =>
    (show Continuous (fun t : ℝ => (t : UnitAddCircle)) from
      continuous_quotient_mk').comp (continuous_apply i)

def latticeCoeff (f : (d → ℝ) → ℂ) (m : d → ℤ) : ℂ :=
  ∫ x, mFourier (-m) (torusPoint x) * f x

private theorem latticeCoeff_eq {f : (d → ℝ) → ℂ} (hi : Integrable f)
    {F : C(UnitAddTorus d, ℂ)}
    (he : ∀ x : d → ℝ, F (torusPoint x) = ∑' n : d → ℤ, f (x + fun i => (n i : ℝ))) :
    mFourierCoeff F = latticeCoeff f := by
  funext m
  let e (x : d → ℝ) := mFourier (-m) (torusPoint x)
  have hc : Continuous e := (mFourier (-m)).continuous.comp torusPoint_cont
  have hi' : Integrable (fun x => e x * f x) := by
    refine hi.norm.mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with x
    have hu : ‖e x‖ ≤ 1 :=
      ((mFourier (-m)).norm_coe_le_norm (torusPoint x)).trans_eq mFourier_norm
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  rw [mFourierCoeff_eq_integral F m 0, latticeCoeff, cube_integral _ hi']
  simp only [Pi.zero_apply, zero_add]
  apply integral_congr_ae
  filter_upwards with x
  change e x * F (torusPoint x) = ∑' n : d → ℤ,
    mFourier (-m) (torusPoint (x + fun i => (n i : ℝ))) * f (x + fun i => (n i : ℝ))
  rw [he x, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [torusPoint_add] <;> rfl

theorem lattice_poisson (f : (d → ℝ) → ℂ) (hi : Integrable f)
    (hc : Continuous (fun x : d → ℝ => ∑' n : d → ℤ, f (x + fun i => (n i : ℝ))))
    (hs : Summable (latticeCoeff f)) :
    HasSum (latticeCoeff f) (∑' n : d → ℤ, f (fun i => (n i : ℝ))) := by
  obtain ⟨F,he⟩ := torus_lift f hc
  have h := latticeCoeff_eq hi (F := F) he
  have hf : Summable (mFourierCoeff F) := by rw [h]; exact hs
  have ha := hasSum_mFourier_series_apply_of_summable hf (torusPoint 0)
  rw [h, show F (torusPoint 0) = _ from he 0] at ha
  have hz (m : d → ℤ) : mFourier m (torusPoint (0 : d → ℝ)) = 1 := by
    simp [mFourier, torusPoint, fourier_eval_zero]
  simpa only [hz, smul_eq_mul, mul_one, zero_add] using ha

end
end FrontierPrime.Expanded
