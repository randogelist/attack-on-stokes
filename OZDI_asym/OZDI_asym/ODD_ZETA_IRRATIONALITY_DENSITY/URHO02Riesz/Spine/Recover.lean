import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Moments
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Tent
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Formula
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Recurrence

/-!
Use the subsequence s = 5,7,... so y = x⁻² introduces y^(3/2)/2.
Both sides can vanish at the compact endpoint even with O(x log x)
growth before the change of variables. The prime moments and continuity come
from Tent. Only the spectral side is required here.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open Filter MeasureTheory Set Infrastructure SplitPNT GrandReadout.Completed

variable {K : Type} [Field K] [NumberField K] (F : FieldCompletion K)

def spectralSide (x : ℝ) : ℝ :=
  x/2 - 1 + 1/(2*x) - archTerm x 1 -
    (∑ k, archTerm x (F.gamma.shift k)) - ∑' i, zeroTerm F x i

theorem compact_recovery {f g : ℝ → ℝ}
    (hf : ContinuousOn (compactRow f) (Icc 0 1))
    (hg : ContinuousOn (compactRow g) (Icc 0 1))
    (mom : ∀ j, compactMoment f j = compactMoment g j) {x : ℝ} (hx : 1 ≤ x) :
    f x = g x := by
  have he : ∀ y ∈ Icc (0:ℝ) 1, compactRow f y - compactRow g y = 0 := by
    refine continuous_zero_of_moments (h := fun y => compactRow f y - compactRow g y)
      (hf.sub hg) ?_
    intro j
    simp only [sub_mul]
    have hj : ContinuousOn (fun y : ℝ => y^j) (Icc 0 1) := continuousOn_id.pow j
    have hfi : IntegrableOn (fun y => compactRow f y * y^j) (Icc (0:ℝ) 1) :=
      (hf.mul hj).integrableOn_Icc
    have hgi : IntegrableOn (fun y => compactRow g y * y^j) (Icc (0:ℝ) 1) :=
      (hg.mul hj).integrableOn_Icc
    rw [integral_sub hfi hgi]
    exact sub_eq_zero.mpr (mom j)
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hy : (x⁻¹)^2 ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ hx)⟩
  have h := sub_eq_zero.mp (he _ hy)
  simp only [compactRow, Real.sqrt_sq (inv_nonneg.mpr hp.le), inv_inv] at h
  exact mul_left_cancel₀ (by positivity : (x⁻¹)^2 * x⁻¹ / 2 ≠ 0) h

/-- Only the compact spectral transform and its continuity are inputs. -/
structure MomentData : Prop where
  spectral_cont : ContinuousOn (compactRow (spectralSide F)) (Icc 0 1)
  spectral : ∀ j : ℕ, compactMoment (spectralSide F) j =
    ((1 / (samplePoint (j+1) - 1) - 1 / (samplePoint (j+1) + 1) -
      ∑ k, 1 / (samplePoint (j+1) + F.gamma.shift k)).re -
      ∑' i, (F.object.completion.pole (j+1) i - F.object.completion.pole (j+1+1) i)) /
      ((degreeAt (j+1) : ℝ) * ((degreeAt (j+1) : ℝ) + 1))

theorem formula_real (ho : F.object.OrderBound) (h : MomentData F)
    {x : ℝ} (hx : 1 ≤ x) : arithmeticSide K x = spectralSide F x := by
  refine compact_recovery (prime_compact_cont F) h.spectral_cont (fun j => ?_) hx
  rw [prime_compact_moment F j, h.spectral j, paired_sample F ho (j+1)]

theorem formula_of_moments (ho : F.object.OrderBound) (h : MomentData F) :
    PairedFormula F := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hx : (1 : ℝ) ≤ ((m^4 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m^4 from (show 0 < m^4 by positivity))
  have he := formula_real F ho h hx
  rw [arithmeticSide, Nat.ceil_natCast] at he
  exact he

end Secondgen.Admission.OddURH.O02Riesz

end
