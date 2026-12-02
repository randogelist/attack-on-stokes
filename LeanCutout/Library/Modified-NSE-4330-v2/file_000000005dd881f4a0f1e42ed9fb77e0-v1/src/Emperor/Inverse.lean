import Emperor.Forward
import SingularClosure.SobolevSmoothRealization
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute Fourier moments give the canonical smooth periodic realization. -/

set_option autoImplicit false

open SingularClosure
open scoped BigOperators ENNReal

namespace Emperor

noncomputable section

section WeightedMembership

set_option maxHeartbeats 1200000

private theorem summable_three_columns {ι : Type*} (w : ι × Fin 3 → ℝ)
    (hw : 0 ≤ w) (hcol : ∀ i : Fin 3, Summable (fun k : ι => w (k, i))) :
    Summable w := by
  apply (summable_prod_of_nonneg (f := w) hw).2
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  have hs : Summable (fun k : ι => ∑ i : Fin 3, w (k, i)) :=
    summable_sum (fun i _ => hcol i)
  simpa only [tsum_fintype] using hs

private theorem memTwo_of_summable_norm {ι : Type*} (f : ι → ℂ)
    (h : Summable (fun i : ι => ‖f i‖)) : Memℓp f 2 := by
  have h1 : Memℓp f 1 := by
    apply memℓp_gen (E := fun _ : ι => ℂ) (p := 1) (f := f)
    simpa only [ENNReal.toReal_one, Real.rpow_one] using h
  exact Memℓp.of_exponent_ge (E := fun _ : ι => ℂ)
    (p := 2) (q := 1) (f := f) h1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Absolute summability of every component implies square summability of the weighted array. -/
theorem AllWeightedMoments.memSobolev {c : FourierCoeff} (hc : AllWeightedMoments c)
    (s : ℕ) : Memℓp (sobolevWeightedCoeff s c) 2 := by
  have hcolumn (i : Fin 3) :
      Summable (fun k : Frequency => ‖sobolevWeightedCoeff s c (k, i)‖) := by
    simpa only [sobolevWeightedCoeff_norm_eq] using hc s i
  exact memTwo_of_summable_norm (ι := FourierIndex) (sobolevWeightedCoeff s c)
    (summable_three_columns (ι := Frequency)
      (fun ki : FourierIndex => ‖sobolevWeightedCoeff s c ki‖)
      (fun ki => norm_nonneg (sobolevWeightedCoeff s c ki)) hcolumn)

end WeightedMembership

/-- The physical field is the pointwise real Fourier series. Its cube Fourier
integrals recover exactly the given array. -/
theorem physical_of_rapid (c : FourierCoeff) (hrapid : AllWeightedMoments c)
    (hreal : SpectralReality c) (hzero : SpectralMeanZero c)
    (hsol : SpectralSolenoidal c) :
    SmoothSigmaZero (smoothFourierSynthesis c) ∧
      datumFourierCoeff (smoothFourierSynthesis c) = c :=
  ALL_SOBOLEV_SMOOTH_PHYSICAL_REALIZATION c
    (AllWeightedMoments.memSobolev hrapid) hreal hzero hsol

end

end Emperor
