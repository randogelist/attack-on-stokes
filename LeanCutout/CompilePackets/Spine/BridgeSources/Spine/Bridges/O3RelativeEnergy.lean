import Spine.Bridges.O3PhysicalRestart
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# O3.4: integral relative-energy comparison

The scalar conclusion is independent of dimension and domain.
The remaining PDE obligation is the physical cross-test inequality
with a locally integrable Serrin coefficient. This file does not
assume that energy solutions are strongly differentiable in time.

Candidate source; no native compilation receipt yet.
-/

namespace AttackOnStokes.Bridges.O3RelativeEnergy
open MeasureTheory Set Filter
open scoped ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

private theorem split_integral {f : ℝ → ℝ} {T s t : ℝ}
    (hi : IntegrableOn f (Icc 0 T)) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    (∫ r in Icc 0 t, f r) =
      (∫ r in Icc 0 s, f r) + (∫ r in Icc s t, f r) := by
  have h1 : IntervalIntegrable f volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
      (hi.mono_set (Icc_subset_Icc_right (hst.trans ht)))
  have h2 : IntervalIntegrable f volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
      (hi.mono_set (Icc_subset_Icc hs ht))
  calc
    _ = ∫ r in 0..t, f r := by
      rw [intervalIntegral.integral_of_le (hs.trans hst),
        integral_Icc_eq_integral_Ioc]
    _ = (∫ r in 0..s, f r) + (∫ r in s..t, f r) :=
      (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hst]
      simp only [← integral_Icc_eq_integral_Ioc]

/-- Integral Gronwall in its zero-data form for a genuinely integrable,
possibly unbounded time coefficient. Pointwise comparison is retained
at every time; no continuity or derivative of the error is assumed. -/
theorem zero_of_volterra {T : ℝ} (hT : 0 ≤ T) (e k : ℝ → ℝ)
    (he : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (hk : ∀ t ∈ Icc 0 T, 0 ≤ k t)
    (hi : IntegrableOn k (Icc 0 T))
    (hprod : IntegrableOn (fun t => k t * e t) (Icc 0 T))
    (bound : ∀ t ∈ Icc 0 T, e t ≤ ∫ r in Icc 0 t, k r * e r) :
    ∀ t ∈ Icc 0 T, e t = 0 := by
  let F : ℝ → ℝ := fun t => ∫ r in Icc 0 t, k r * e r
  let K : ℝ → ℝ := fun t => ∫ r in Icc 0 t, k r
  have hFc : ContinuousOn F (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive_Icc hprod
  have hKc : ContinuousOn K (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive_Icc hi
  have F0 : F 0 = 0 := by simp [F]
  have Fnonneg (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ F t :=
    (he t ht).trans (bound t ht)
  have Fmono : MonotoneOn F (Icc 0 T) := by
    intro x hx y hy hxy
    have split := split_integral hprod hx.1 hxy hy.2
    have hn : 0 ≤ ∫ r in Icc x y, k r * e r := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy]
      exact intervalIntegral.integral_nonneg hxy
        (fun r hr => mul_nonneg
          (hk r ⟨hx.1.trans hr.1, hr.2.trans hy.2⟩)
          (he r ⟨hx.1.trans hr.1, hr.2.trans hy.2⟩))
    change F y = F x + _ at split
    linarith
  have FT : F T = 0 := by
    by_contra hFT
    let Z : Set ℝ := Icc 0 T ∩ F ⁻¹' ({0} : Set ℝ)
    have hsubcont : Continuous (fun t : Icc (0:ℝ) T => F t) :=
      continuousOn_iff_continuous_domRestrict.mp hFc
    have hZclosed : IsClosed Z := by
      apply (isClosed_Icc.inter_preimage_val_iff
        (t := F ⁻¹' ({0} : Set ℝ))).mp
      exact isClosed_singleton.preimage hsubcont
    have hZcompact : IsCompact Z :=
      isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
    have hZnonempty : Z.Nonempty := ⟨0, ⟨⟨le_rfl,hT⟩, F0⟩⟩
    obtain ⟨s, hs⟩ := hZcompact.exists_isGreatest hZnonempty
    have hsI : s ∈ Icc 0 T := hs.1.1
    have hFs : F s = 0 := hs.1.2
    have hsT : s < T := lt_of_le_of_ne hsI.2 (fun h => hFT (h ▸ hFs))
    obtain ⟨eta, heta, near⟩ :=
      (Metric.continuousWithinAt_iff.mp (hKc s hsI)) 1 zero_lt_one
    let r := min T (s+eta/2)
    have hsr : s < r := lt_min hsT (by linarith)
    have hrI : r ∈ Icc 0 T := ⟨hsI.1.trans hsr.le, min_le_left _ _⟩
    have hrclose : dist r s < eta := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsr.le)]
      have h := min_le_right T (s+eta/2)
      change r ≤ s+eta/2 at h
      linarith
    have hnear := near hrI hrclose
    have hkdiff : K r - K s < 1 := by
      rw [Real.dist_eq] at hnear
      exact (abs_lt.mp hnear).2
    have hKsplit := split_integral hi hsI.1 hsr.le hrI.2
    change K r = K s + _ at hKsplit
    have hmass : (∫ t in Icc s r, k t) < 1 := by linarith
    have hFrpos : 0 < F r := by
      apply lt_of_le_of_ne (Fnonneg r hrI)
      intro hz
      have hrZ : r ∈ Z := ⟨hrI,hz.symm⟩
      exact (not_le_of_gt hsr) (hs.2 hrZ)
    have hp := hprod.mono_set (Icc_subset_Icc hsI.1 hrI.2)
    have hki := hi.mono_set (Icc_subset_Icc hsI.1 hrI.2)
    have hb : (∫ t in Icc s r, k t * e t) ≤
        ∫ t in Icc s r, F r * k t := by
      apply setIntegral_mono_on hp (hki.const_mul (F r)) measurableSet_Icc
      intro t ht
      have htI : t ∈ Icc 0 T := ⟨hsI.1.trans ht.1,ht.2.trans hrI.2⟩
      calc
        k t * e t ≤ k t * F r := mul_le_mul_of_nonneg_left
          ((bound t htI).trans (Fmono htI hrI ht.2)) (hk t htI)
        _ = _ := mul_comm _ _
    rw [integral_const_mul] at hb
    have hFsplit := split_integral hprod hsI.1 hsr.le hrI.2
    change F r = F s + _ at hFsplit
    linarith only [hFsplit,hFs,hb,mul_lt_mul_of_pos_left hmass hFrpos]
  intro t ht
  exact le_antisymm ((bound t ht).trans ((Fmono ht ⟨hT,le_rfl⟩ ht.2).trans_eq FT))
    (he t ht)

section Physical
open D3_QFB.EnergyPath WeakQFDimensional

variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)

/-- Same physical L² path from an actual time-integrated relative
energy comparison. The nonlinear estimate and cross-testing must
provide the inequality, not equality of paths as a premise. -/
theorem paths_equal_of_relative_energy (u v : ℝ → Field M) (k : ℝ → ℝ)
    (hk : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hi : ∀ T, 0 ≤ T → IntegrableOn k (Icc 0 T))
    (hp : ∀ T, 0 ≤ T → IntegrableOn (fun t => k t * ‖u t-v t‖^2) (Icc 0 T))
    (hb : ∀ t, 0 ≤ t → ‖u t-v t‖^2 ≤
      ∫ r in Icc 0 t, k r * ‖u r-v r‖^2) :
    ∀ t, 0 ≤ t → u t = v t := by
  intro t ht
  have hz := zero_of_volterra ht (fun r => ‖u r-v r‖^2) k
    (fun _ _ => sq_nonneg _) (fun r hr => hk r hr.1)
    (hi t ht) (hp t ht) (fun r hr => hb r hr.1) t ⟨ht,le_rfl⟩
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith only [hz,norm_nonneg (u t-v t)]

end Physical
#check @zero_of_volterra
#check @paths_equal_of_relative_energy
end
end AttackOnStokes.Bridges.O3RelativeEnergy
