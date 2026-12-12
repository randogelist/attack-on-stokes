import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Disk mean value from the pinned circle mean and polar integration.
This is source preparation, not native verification. -/
set_option autoImplicit false
noncomputable section
open Complex Real Set Metric MeasureTheory Filter Topology
open scoped Topology

namespace Zeta7GDMRH

private theorem circle_in_closedDisk {c : ℂ} {R : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) :
    circleMap c p.1 p.2 ∈ closedBall c R := by
  have hs : circleMap c p.1 p.2 ∈ sphere c |p.1| := by
    rw [← range_circleMap]
    exact ⟨p.2, rfl⟩
  apply mem_closedBall.mpr
  rw [mem_sphere.mp hs, abs_of_nonneg hp.1.1]
  exact hp.1.2

theorem diskIntegral_polar (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : ContinuousOn f (closedBall c R)) :
    (∫ z in ball c R, f z) =
      ∫ r in Ioo 0 R, ∫ θ in Ioo (-Real.pi) Real.pi,
        r • f (circleMap c r θ) := by
  let F : ℂ → ℂ := (ball (0 : ℂ) R).indicator (fun z => f (c + z))
  have htrans : (∫ z in ball c R, f z) = ∫ z, F z := by
    calc
      _ = ∫ z, (ball c R).indicator f z :=
        (integral_indicator measurableSet_ball).symm
      _ = ∫ z, (ball c R).indicator f (c + z) :=
        (integral_add_left_eq_self c (μ := volume)
          (f := (ball c R).indicator f)).symm
      _ = ∫ z, F z := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        have hm : c + z ∈ ball c R ↔ z ∈ ball (0 : ℂ) R := by
          simp [mem_ball, dist_eq_norm, add_sub_cancel_left]
        change (ball c R).indicator f (c + z) =
          (ball (0 : ℂ) R).indicator (fun z => f (c + z)) z
        by_cases hz : z ∈ ball (0 : ℂ) R
        · rw [Set.indicator_of_mem (hm.mpr hz), Set.indicator_of_mem hz]
        · have hcz : c + z ∉ ball c R := fun h => hz (hm.mp h)
          rw [Set.indicator_of_notMem hcz, Set.indicator_of_notMem hz]
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi
  let V : Set (ℝ × ℝ) := {p | p.1 < R}
  let G : ℝ × ℝ → ℂ := fun p => p.1 • f (circleMap c p.1 p.2)
  have hU : MeasurableSet U := measurableSet_Ioi.prod measurableSet_Ioo
  have hV : MeasurableSet V := measurableSet_lt measurable_fst measurable_const
  have hUV : U ∩ V = Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [U, V, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_ofPred_eq]
    tauto
  have hpolar : (∫ z, F z) = ∫ p in U, p.1 • F (Complex.polarCoord.symm p) := by
    simpa [U, Complex.polarCoord_target] using (Complex.integral_comp_polarCoord_symm F).symm
  have hind : (∫ p in U, p.1 • F (Complex.polarCoord.symm p)) =
      ∫ p in U, V.indicator G p := by
    apply setIntegral_congr_fun hU
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have hm : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R ↔ p.1 < R := by
      simp [mem_ball, dist_eq_norm, Complex.norm_polarCoord_symm, abs_of_pos hp0]
    have hpmap : c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
      rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I] <;> simp
    change p.1 • (ball (0 : ℂ) R).indicator (fun z => f (c + z))
        (Complex.polarCoord.symm p) = V.indicator G p
    by_cases hr : p.1 < R
    · have hv : p ∈ V := hr
      rw [Set.indicator_of_mem (hm.mpr hr), Set.indicator_of_mem hv]
      change p.1 • f (c + Complex.polarCoord.symm p) = p.1 • f (circleMap c p.1 p.2)
      rw [hpmap]
    · have hnot : Complex.polarCoord.symm p ∉ ball (0 : ℂ) R := fun h => hr (hm.mp h)
      have hv : p ∉ V := hr
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hv, smul_zero]
  have hgc : ContinuousOn G (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) := by
    unfold G
    apply continuous_fst.continuousOn.smul
    exact hf.comp circleMap.continuous.continuousOn (fun _ hp => circle_in_closedDisk hp)
  have hgi : IntegrableOn G (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi)
      (volume : Measure (ℝ × ℝ)) :=
    (hgc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  calc
    _ = ∫ z, F z := htrans
    _ = ∫ p in U, p.1 • F (Complex.polarCoord.symm p) := hpolar
    _ = ∫ p in U, V.indicator G p := hind
    _ = ∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, G p := by
      rw [setIntegral_indicator hV, hUV]
    _ = ∫ r in Ioo 0 R, ∫ θ in Ioo (-Real.pi) Real.pi, r • f (circleMap c r θ) := by
      rw [Measure.volume_eq_prod ℝ ℝ] at hgi ⊢
      exact setIntegral_prod G hgi

theorem diskIntegral_mean (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z) :
    (∫ z in ball c R, f z) = (Real.pi * R ^ 2) • f c := by
  have hcont : ContinuousOn f (closedBall c R) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  rw [diskIntegral_polar f c R hcont]
  have hinner (r : ℝ) (hr : r ∈ Ioo 0 R) :
      (∫ θ in Ioo (-Real.pi) Real.pi, r • f (circleMap c r θ)) =
        r • ((2 * Real.pi) • f c) := by
    have hsub : closedBall c |r| ⊆ closedBall c R :=
      closedBall_subset_closedBall (by rw [abs_of_pos hr.1]; exact hr.2.le)
    have hm : Real.circleAverage f c r = f c := by
      apply circleAverage_of_differentiable_on_off_countable (s := ∅) countable_empty
      · exact hcont.mono hsub
      · intro z hz
        exact hf z (hsub (ball_subset_closedBall hz.1))
    rw [Real.circleAverage_eq_integral_add (-Real.pi)] at hm
    have hshift := intervalIntegral.integral_comp_add_right
      (a := 0) (b := 2 * Real.pi) (fun θ : ℝ => f (circleMap c r θ)) (-Real.pi)
    rw [hshift] at hm
    have he : 2 * Real.pi + -Real.pi = Real.pi := by ring
    rw [zero_add, he, intervalIntegral.integral_of_le
      (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo] at hm
    have hm' := congrArg (fun z : ℂ => (2 * Real.pi) • z) hm
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hangle : (∫ θ in Ioo (-Real.pi) Real.pi, f (circleMap c r θ)) =
        (2 * Real.pi) • f c := by
      simpa only [smul_smul, mul_inv_cancel₀ hpi, one_smul] using hm'
    rw [integral_smul, hangle]
  calc
    _ = ∫ r in Ioo 0 R, r • ((2 * Real.pi) • f c) :=
      setIntegral_congr_fun measurableSet_Ioo hinner
    _ = (∫ r in Ioo 0 R, r) • ((2 * Real.pi) • f c) :=
      integral_smul_const (fun r : ℝ => r) _
    _ = (Real.pi * R ^ 2) • f c := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
        integral_id, smul_smul]
      congr 1
      ring

theorem diskEvaluation_le (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z) :
    (Real.pi * R ^ 2) * ‖f c‖ ≤ ∫ z in ball c R, (1 + ‖f z‖ ^ 2) := by
  have hcont : ContinuousOn f (closedBall c R) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hn : IntegrableOn (fun z => ‖f z‖) (ball c R) volume :=
    (hcont.norm.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsq : IntegrableOn (fun z => 1 + ‖f z‖ ^ 2) (ball c R) volume :=
    ((continuous_const.continuousOn.add (hcont.norm.pow 2)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  calc
    _ = ‖(Real.pi * R ^ 2) • f c‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.pi * R ^ 2)]
    _ = ‖∫ z in ball c R, f z‖ := by rw [diskIntegral_mean f c R hR hf]
    _ ≤ ∫ z in ball c R, ‖f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in ball c R, (1 + ‖f z‖ ^ 2) := by
      apply setIntegral_mono_on hn hsq measurableSet_ball
      intro z _
      nlinarith [sq_nonneg (‖f z‖ - 1)]

theorem localL2_to_uniformRealBound (F : ℕ → ℂ → ℂ) (C : ℝ)
    (hhol : ∀ j z, z ∈ closedBall (1 : ℂ) (1 / 4) → DifferentiableAt ℂ (F j) z)
    (hL2 : ∀ j, (∫ z in ball (1 : ℂ) (1 / 4), ‖F j z‖ ^ 2) ≤ C) :
    ∃ B : ℝ, ∀ j : ℕ, ∀ σ : ℝ, 1 < σ → σ < 1 + 1 / 8 →
      ‖F j (σ : ℂ)‖ ≤ B := by
  let B0 : Set ℂ := ball (1 : ℂ) (1 / 4)
  let A : ℝ := (volume : Measure ℂ).real B0
  let a : ℝ := Real.pi * (1 / 8 : ℝ) ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨(A + C) / a, ?_⟩
  intro j σ hσ hσ'
  have hdist : dist (σ : ℂ) (1 : ℂ) < 1 / 8 := by
    rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσ.le)]
    linarith
  have hclosed : closedBall (σ : ℂ) (1 / 8) ⊆ closedBall (1 : ℂ) (1 / 4) := by
    intro z hz
    have ht := dist_triangle z (σ : ℂ) (1 : ℂ)
    have hz' := mem_closedBall.mp hz
    exact mem_closedBall.mpr (by linarith)
  have hball : ball (σ : ℂ) (1 / 8) ⊆ B0 := by
    intro z hz
    have ht := dist_triangle z (σ : ℂ) (1 : ℂ)
    have hz' := mem_ball.mp hz
    exact mem_ball.mpr (by linarith)
  have hcont : ContinuousOn (F j) (closedBall (1 : ℂ) (1 / 4)) :=
    fun z hz => (hhol j z hz).continuousAt.continuousWithinAt
  have hi1 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) B0 volume :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (1 : ℂ) (1 / 4))).mono_set ball_subset_closedBall
  have hi2 : IntegrableOn (fun z => ‖F j z‖ ^ 2) B0 volume :=
    ((hcont.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hi : IntegrableOn (fun z => 1 + ‖F j z‖ ^ 2) B0 volume := hi1.add hi2
  have heval := diskEvaluation_le (F j) (σ : ℂ) (1 / 8) (by norm_num)
    (fun z hz => hhol j z (hclosed hz))
  have hmono : (∫ z in ball (σ : ℂ) (1 / 8), (1 + ‖F j z‖ ^ 2)) ≤
      ∫ z in B0, (1 + ‖F j z‖ ^ 2) := by
    apply setIntegral_mono_set hi
    · exact Eventually.of_forall (fun z => by positivity)
    · exact Eventually.of_forall (fun z hz => hball hz)
  have htotal : (∫ z in B0, (1 + ‖F j z‖ ^ 2)) ≤ A + C := by
    rw [integral_add hi1 hi2, setIntegral_const, smul_eq_mul, mul_one]
    change A + (∫ z in ball (1 : ℂ) (1 / 4), ‖F j z‖ ^ 2) ≤ A + C
    linarith [hL2 j]
  apply (le_div_iff₀ ha).mpr
  simpa only [a, mul_comm] using heval.trans (hmono.trans htotal)

end Zeta7GDMRH
