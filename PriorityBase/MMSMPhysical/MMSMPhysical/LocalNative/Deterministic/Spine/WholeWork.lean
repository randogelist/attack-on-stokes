import MMSMPhysical.LocalNative.main
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! D05. Whole-space work identities from slice norms and solenoidality. -/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ}
local notation "X" => Euclidean.Space d

structure EnergyJets (u : Euclidean.Field d) : Prop where
  bounded : MemLp u ∞ volume
  first : ∀ i, MemLp (Euclidean.spatialDerivative u i) 2 volume
  diagonal : ∀ i, MemLp (Euclidean.spatialDerivative (Euclidean.spatialDerivative u i) i) 2 volume

namespace EnergyJets
variable {u : Euclidean.Field d}

private theorem inner_integrable {v : Euclidean.Field d}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => ⟪u x, v x⟫_ℝ) volume :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (.of_forall fun _ => norm_inner_le_norm _ _)

private theorem component {v : Euclidean.Field d} (h : MemLp v 2 volume) (i : Fin d) :
    MemLp (fun x => v x i) 2 volume := by
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  exact h.continuousLinearMap_comp L

private theorem component_deriv (hu : ContDiff ℝ ∞ u) (i : Fin d) (x : X) :
    fderiv ℝ (fun y => u y i) x (Euclidean.basis i) =
      Euclidean.spatialDerivative u i x i := by
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  exact congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis i))
    ((L.hasFDerivAt.comp x ((hu.differentiable (by simp) x).hasFDerivAt)).fderiv)

private theorem against_gradient (h : EnergyJets u) (hu : ContDiff ℝ ∞ u)
    (hu₂ : MemLp u 2 volume) (hdiv : ∀ x, Euclidean.divergence u x = 0)
    {q : X → ℝ} (hq : ContDiff ℝ ∞ q) (hq₂ : MemLp q 2 volume)
    (hd : ∀ i : Fin d, MemLp (fun x => fderiv ℝ q x (Euclidean.basis i)) 2 volume) :
    (∫ x, ∑ i : Fin d, u x i * fderiv ℝ q x (Euclidean.basis i)) = 0 := by
  have ha (i : Fin d) :
      Integrable (fun x => u x i * fderiv ℝ q x (Euclidean.basis i)) volume :=
    (component hu₂ i).integrable_mul (hd i)
  have hb (i : Fin d) :
      Integrable (fun x => Euclidean.spatialDerivative u i x i * q x) volume :=
    (component (h.first i) i).integrable_mul hq₂
  have he (i : Fin d) :
      (∫ x, u x i * fderiv ℝ q x (Euclidean.basis i)) =
      -(∫ x, Euclidean.spatialDerivative u i x i * q x) := by
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    have hc : ContDiff ℝ ∞ (fun x => u x i) := L.contDiff.comp hu
    have hh : Integrable (fun x =>
        fderiv ℝ (fun y => u y i) x (Euclidean.basis i) * q x) := by
      simp only [component_deriv hu]
      exact hb i
    have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun x => u x i) (g := q) (v := Euclidean.basis i)
      hh (ha i) ((component hu₂ i).integrable_mul hq₂)
      (fun x _ => hc.differentiable (by simp) x)
      (fun x _ => hq.differentiable (by simp) x)
    simpa only [component_deriv hu] using e
  rw [integral_finsetSum Finset.univ (fun i _ => ha i)]
  simp_rw [he]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (fun i _ => hb i)]
  have hs (x : X) : (∑ i : Fin d, Euclidean.spatialDerivative u i x i) = 0 := hdiv x
  simp only [← Finset.sum_mul, hs, zero_mul, integral_zero, neg_zero]

theorem pressure (h : EnergyJets u) (hu : ContDiff ℝ ∞ u) (hu₂ : MemLp u 2 volume)
    (hdiv : ∀ x, Euclidean.divergence u x = 0)
    {q : X → ℝ} (hq : ContDiff ℝ ∞ q) (hq₂ : MemLp q 2 volume)
    (hg : MemLp (Euclidean.gradient q) 2 volume) :
    (∫ x, ⟪u x, Euclidean.gradient q x⟫_ℝ) = 0 := by
  rw [← h.against_gradient hu hu₂ hdiv hq hq₂ (fun i => component hg i)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp [PiLp.inner_apply, RCLike.inner_apply, Euclidean.gradient, mul_comm]

private theorem self_deriv (hu : ContDiff ℝ ∞ u) (i : Fin d) (x : X) :
    fderiv ℝ (fun y => ⟪u y, u y⟫_ℝ) x (Euclidean.basis i) =
      2 * ⟪u x, Euclidean.spatialDerivative u i x⟫_ℝ := by
  unfold Euclidean.spatialDerivative
  rw [fderiv_inner_apply ℝ (hu.differentiable (by simp) x)
    (hu.differentiable (by simp) x), real_inner_comm (fderiv ℝ u x (Euclidean.basis i))]
  ring

theorem transport (h : EnergyJets u) (hu : ContDiff ℝ ∞ u) (hu₂ : MemLp u 2 volume)
    (hdiv : ∀ x, Euclidean.divergence u x = 0) :
    (∫ x, ⟪u x, fderiv ℝ u x (u x)⟫_ℝ) = 0 := by
  let q := fun x => ⟪u x, u x⟫_ℝ
  have hq : ContDiff ℝ ∞ q := hu.inner ℝ hu
  have hq₂ : MemLp q 2 volume := by
    have hm : MemLp (fun x => ‖u x‖ * ‖u x‖) 2 volume :=
      h.bounded.norm.mul' hu₂.norm
    exact hm.mono' (hu₂.aestronglyMeasurable.inner hu₂.aestronglyMeasurable)
      (.of_forall fun x => norm_inner_le_norm _ _)
  have hd (i : Fin d) : MemLp (fun x => fderiv ℝ q x (Euclidean.basis i)) 2 volume := by
    have hm : MemLp (fun x => ‖u x‖ * ‖Euclidean.spatialDerivative u i x‖) 2 volume :=
      (h.first i).norm.mul' h.bounded.norm
    apply (hm.const_mul 2).mono'
      ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    exact .of_forall fun x => by
      dsimp only [q]
      rw [self_deriv hu i x, norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
  have hz : 2 * (∫ x, ⟪u x, fderiv ℝ u x (u x)⟫_ℝ) = 0 := by
    rw [← h.against_gradient hu hu₂ hdiv hq hq₂ hd, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun x => by
      have split : (∑ j : Fin d, u x j • Euclidean.basis j) = u x := by
        ext k
        change (PiLp.proj 2 (fun _ : Fin d => ℝ) k : X →L[ℝ] ℝ)
          (∑ j : Fin d, u x j • Euclidean.basis j) = u x k
        rw [map_sum]
        simp [Euclidean.basis]
      have he := congrArg (fun v => ⟪u x, fderiv ℝ u x v⟫_ℝ) split
      simp only [map_sum, map_smul, inner_sum, real_inner_smul_right] at he
      dsimp only [q]
      rw [← he, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [self_deriv hu i x]
      unfold Euclidean.spatialDerivative
      ring
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem diffusion (h : EnergyJets u) (hu : ContDiff ℝ ∞ u) (hu₂ : MemLp u 2 volume) :
    (∫ x, ⟪u x, Euclidean.laplacian u x⟫_ℝ) ≤ 0 := by
  change (∫ x, ⟪u x, ∑ i : Fin d,
    Euclidean.spatialDerivative (Euclidean.spatialDerivative u i) i x⟫_ℝ) ≤ 0
  simp only [inner_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => inner_integrable hu₂ (h.diagonal i))]
  apply Finset.sum_nonpos
  intro i _
  have hs : ContDiff ℝ ∞ (Euclidean.spatialDerivative u i) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have he : (∫ x, ⟪u x, Euclidean.spatialDerivative (Euclidean.spatialDerivative u i) i x⟫_ℝ) =
      -(∫ x, ⟪Euclidean.spatialDerivative u i x, Euclidean.spatialDerivative u i x⟫_ℝ) :=
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (B := innerSL ℝ) (f := u) (g := Euclidean.spatialDerivative u i) (v := Euclidean.basis i)
      (inner_integrable (h.first i) (h.first i)) (inner_integrable hu₂ (h.diagonal i))
      (inner_integrable hu₂ (h.first i))
      (fun x _ => hu.differentiable (by simp) x) (fun x _ => hs.differentiable (by simp) x)
  rw [he, neg_nonpos]
  exact integral_nonneg (fun x => by rw [real_inner_self_eq_norm_sq]; positivity)

end EnergyJets
end MMSMPhysical.LocalNative.Deterministic
end
