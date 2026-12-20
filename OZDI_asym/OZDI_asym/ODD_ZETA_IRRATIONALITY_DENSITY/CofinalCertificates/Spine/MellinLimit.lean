import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.PolyMellin
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Approximation
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Profile
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Passing from polynomial Mellin integrals to the disk profile by continuity
of the real L² inner product on the unit interval. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Filter MeasureTheory Set
open scoped Topology

local notation "μ₀" => ((volume : Measure ℝ).restrict (Ioc 0 1))

private theorem unit_inner {f g : ℝ → ℝ} (hf : MemLp f 2 μ₀) (hg : MemLp g 2 μ₀) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ t in (0 : ℝ)..1, f t * g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t ht hu
  rw [ht, hu, Real.inner_apply]

theorem poly_pairing_tendsto (p : ℕ → (ℕ →₀ ℝ)) (h : PolyApprox p)
    {g : ℝ → ℝ} (hg : MemLp g 2 μ₀) :
    Tendsto (fun i => ∫ t in (0 : ℝ)..1, polyVal (p i) t * g t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, fractInv t * g t)) := by
  have ht := (poly_tendsto p h).inner (𝕜 := ℝ) (tendsto_const_nhds (x := hg.toLp g))
  rw [unit_inner fractInv_memLp hg] at ht
  apply ht.congr'
  exact Eventually.of_forall fun i => unit_inner (polyVal_memLp (p i)) hg

theorem profile_limit (p : ℕ → (ℕ →₀ ℝ)) (h : PolyApprox p)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun i => 1 - (r : ℂ) * (∑' n : ℕ, (polySeq (p i) n : ℂ) * (r : ℂ)^n))
      atTop (𝓝 (diskProfile (r : ℂ))) := by
  have he : 0 ≤ 1 / (1 - r) - 1 := by
    rw [sub_nonneg, le_div_iff₀ (sub_pos.mpr hr'), one_mul]
    exact sub_le_self _ hr.le
  have hc := Real.continuous_rpow_const he
  have hw : MemLp (fun t : ℝ => t ^ (1 / (1 - r) - 1)) 2 μ₀ :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      (((hc.pow 2).intervalIntegrable 0 1).1)
  have ht := ((poly_pairing_tendsto p h hw).const_mul (1 / (1 - r))).ofReal
  rw [profile_real hr hr']
  apply ((tendsto_const_nhds (x := (1 : ℂ))).sub (ht.const_mul (r : ℂ))).congr'
  exact Eventually.of_forall fun i => by rw [poly_mellin (p i) hr hr']

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
