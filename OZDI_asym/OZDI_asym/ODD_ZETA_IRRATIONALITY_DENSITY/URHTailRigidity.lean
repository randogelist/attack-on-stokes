import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRigidity
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHTailFill
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHTailPolynomial
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHTailDelta

/-!
# Eventual half-row rigidity

A finite set of missing initial rows produces a polynomial correction.
After subtracting it, the periodic extension still has polynomial growth.
Decay of the original binomial transform removes the finite correction.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter
open scoped Topology

private theorem local_period {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B)
    (ho : ∀ m, KernelRow d m) {F : ℂ → ℂ}
    (he : ∀ z : ℂ, ‖z‖ < 3/5 → (∑' j : ℕ, d j * z^(2*j+2)) = F z)
    (z : ℂ) (hz : ‖z-1/2‖ < 1/10) : F z = F (z-1) := by
  have hc : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  have h₁ : ‖(1/2:ℂ)+(z-1/2)‖ < 3/5 :=
    (norm_add_le _ _).trans_lt (by linarith)
  have h₂ : ‖(1/2:ℂ)-(z-1/2)‖ < 3/5 :=
    (norm_sub_le _ _).trans_lt (by linarith)
  rw [show (1/2:ℂ)+(z-1/2) = z by ring] at h₁
  rw [show (1/2:ℂ)-(z-1/2) = -(z-1) by ring, norm_neg] at h₂
  rw [← he z h₁, ← he (z-1) h₂]
  have hr := half_reflection hb ho hz
  rw [show (1/2:ℂ)+(z-1/2) = z by ring,
      show (1/2:ℂ)-(z-1/2) = -(z-1) by ring] at hr
  refine hr.trans (tsum_congr fun j => ?_)
  simp only [pow_add, pow_mul, neg_sq]

private theorem no_periodic_tail {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B)
    (ho : ∀ m, KernelRow d m) {F : ℂ → ℂ}
    (he : ∀ z : ℂ, ‖z‖ < 3/5 → (∑' j : ℕ, d j * z^(2*j+2)) = F z)
    (ha : ∀ z : ℂ, |z.re| < 3/5 → DifferentiableAt ℂ F z)
    (n : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ z : ℂ, |z.re| < 3/5 → ‖F z‖ ≤ C * (1+‖z‖)^n) (hf : F 0 = 0) :
    d = 0 := by
  obtain ⟨G, hG, hp, hF, ht⟩ :=
    periodize_strip ha (extend_overlap ha (local_period hb ho he))
  have hg' (w : ℂ) : ‖G w‖ ≤ C * (1+‖w‖)^n := by
    obtain ⟨t, hrt, hnt, hw⟩ := ht w
    rw [hw]
    exact (hg t (hrt.trans_lt (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith) n) hc)
  apply recover_coefficients hb
  intro t ht
  rw [he t ht, ← hF t ((Complex.abs_re_le_norm t).trans_lt ht),
    periodic_polynomial_constant n hG hp hc hg' t, hF 0 (by norm_num), hf]

theorem eventual_kernel_support {d : ℕ → ℂ} {B C : ℝ} (hb : ∀ j, ‖d j‖ ≤ B)
    (hd : ∀ k, ‖delta d k‖ ≤ C) (N : ℕ) (ho : ∀ m, N ≤ m → KernelRow d m) :
    ∀ j, N ≤ j → d j = 0 := by
  obtain ⟨a, ha, hr⟩ := fill_head hb N ho
  have ht : Tendsto a atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_ge_atTop N).mono (fun j hj => (ha j hj).symm)
  obtain ⟨A,hA⟩ := (Metric.isBounded_range_of_tendsto a ht).exists_norm_le
  have he : ∀ j, ‖d j - a j‖ ≤ B + A :=
    fun j => (norm_sub_le _ _).trans (add_le_add (hb j) (hA _ ⟨j,rfl⟩))
  let F : ℂ → ℂ := fun z => stripSeries d z - headPoly a N z
  have hid (z : ℂ) (hz : ‖z‖ < 3/5) :
      (∑' j : ℕ, (d j - a j) * z^(2*j+2)) = F z := by
    exact (headPoly_sub hb ha hz).trans (congrArg (fun w : ℂ => w - headPoly a N z)
      (euler_series hd hz))
  have hf (z : ℂ) (hz : |z.re| < 3/5) : DifferentiableAt ℂ F z :=
    (strip_diff hd hz).sub (headPoly_diff a N z)
  have hc := (norm_nonneg _).trans (hd 0)
  obtain ⟨D,hD,hp⟩ := headPoly_growth a N
  have hg (z : ℂ) (hz : |z.re| < 3/5) :
      ‖F z‖ ≤ (16*C+D) * (1+‖z‖)^(2*N+2) := by
    rw [add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((strip_growth hd hz).trans ?_) (hp z))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) 2).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega))
  have hz : F 0 = 0 := by simp [F, stripSeries, headPoly_zero]
  have hzero := no_periodic_tail (d := fun j => d j - a j) he hr hid hf (2*N+2) (by positivity : 0 ≤ 16*C+D) hg hz
  intro j hj
  have h : d j - a j = 0 := congrFun hzero j
  exact (sub_eq_zero.mp h).trans (ha j hj)

theorem eventual_kernel_zero {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B)
    (hd : Tendsto (delta d) atTop (𝓝 0)) (N : ℕ) (ho : ∀ m, N ≤ m → KernelRow d m) :
    d = 0 := by
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ hd).exists_norm_le
  exact finite_delta_zero N
    (eventual_kernel_support hb (fun k => hC _ ⟨k,rfl⟩) N ho) hd

#print axioms eventual_kernel_support
#print axioms eventual_kernel_zero

end Secondgen.Admission.OddURH

end
