import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace AttackOnStokes.Bridges.CriticalDampedPhase

open Set Filter Complex
open scoped Topology ContDiff BoundedContinuousFunction

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def value (N j : ℕ) (w q x : ℝ) : ℂ :=
  ((w^N : ℝ)⁻¹ : ℝ) * (I * (q:ℂ))^j * exp ((x:ℂ) * (I * q))

private theorem scalar_deriv (N j : ℕ) (w q x : ℝ) :
    HasDerivAt (value N j w q) (value N (j+1) w q x) x := by
  let k := I * (q:ℂ)
  have he := ((Complex.hasDerivAt_exp ((x:ℂ)*k)).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).mul_const k)).comp_ofReal
  have H := he.const_mul ((Complex.ofReal ((w^N)⁻¹))*k^j)
  change HasDerivAt (fun z : ℝ => Complex.ofReal ((w^N)⁻¹) * k^j * exp ((z:ℂ)*k)) _ x
  apply H.congr_deriv
  simp only [value, k, pow_succ, one_mul]
  ring

private theorem scalar_bound {N j : ℕ} (hj : j ≤ N) {w q : ℝ} (hw : 1 ≤ w) (hq : |q| ≤ w) (x : ℝ) :
    ‖value N j w q x‖ ≤ 1 := by
  have hp := zero_lt_one.trans_le hw
  have e : ‖exp ((x:ℂ) * (I * q))‖ = 1 := by simp [Complex.norm_exp,Complex.mul_re]
  unfold value
  rw [norm_mul,e,mul_one,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hp.le N))]
  calc
    _ ≤ (w^N)⁻¹ * w^N := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (abs_nonneg q) hq j).trans (pow_le_pow_right₀ hw hj)) (by positivity)
    _ = _ := inv_mul_cancel₀ (pow_ne_zero _ hp.ne')

private theorem quadratic {f g : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (g x) x)
    (lip : ∀ x y, ‖g y - g x‖ ≤ ‖y-x‖) (x y : ℝ) :
    ‖f y-f x-(y-x) • g x‖ ≤ ‖y-x‖ * ‖y-x‖ := by
  let F := fun z : ℝ => f z - (z-x) • g x
  have der (z : ℝ) : HasDerivAt F (g z - g x) z := by
    simpa only [F,id_eq,one_smul,Pi.sub_def] using (hd z).sub (((hasDerivAt_id z).sub_const x).smul_const (g x))
  have D := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (der z).differentiableAt) (C := ‖y-x‖) (fun z hz => by
      rw [(der z).deriv]; exact (lip x z).trans (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz))
    (Metric.mem_closedBall_self (norm_nonneg _)) (show y ∈ Metric.closedBall x ‖y-x‖ by simp [dist_eq_norm])
  simpa only [F,sub_self,zero_smul,sub_zero,sub_right_comm (f y)] using D

variable {G : Type*} [TopologicalSpace G]
variable (w q : G → ℝ) (cw : Continuous w) (cq : Continuous q)
variable (hw : ∀ ξ, 1 ≤ w ξ) (hq : ∀ ξ, |q ξ| ≤ w ξ)

def jet (N j : ℕ) (hj : j ≤ N) (x : ℝ) : G →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ξ => value N j (w ξ) (q ξ) x)
    (by
      have ci := (cw.pow N).inv₀ (fun ξ => pow_ne_zero N (zero_lt_one.trans_le (hw ξ)).ne')
      have ck : Continuous (fun ξ => I * (q ξ : ℂ)) := continuous_const.mul (Complex.continuous_ofReal.comp cq)
      exact ((Complex.continuous_ofReal.comp ci).mul (ck.pow j)).mul
        (Complex.continuous_exp.comp (continuous_const.mul ck))) 1
    (fun ξ => scalar_bound hj (hw ξ) (hq ξ) x)

omit [TopologicalSpace G] in
include hw hq in
private theorem lip {N j : ℕ} (hj : j+1 ≤ N) (ξ : G) (x y : ℝ) :
    ‖value N j (w ξ) (q ξ) y - value N j (w ξ) (q ξ) x‖ ≤ ‖y-x‖ := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (scalar_deriv N j (w ξ) (q ξ) z).differentiableAt)
    (C := 1) (fun z _ => (scalar_deriv N j (w ξ) (q ξ) z).deriv ▸ scalar_bound hj (hw ξ) (hq ξ) z)
    (mem_univ x) (mem_univ y)
  simpa only [one_mul] using h

private theorem jet_deriv {N j : ℕ} (hj : j+2 ≤ N) (x : ℝ) :
    HasDerivAt (jet w q cw cq hw hq N j (by omega))
      (jet w q cw cq hw hq N (j+1) (by omega) x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    apply (BoundedContinuousFunction.norm_le (norm_nonneg t)).mpr
    intro ξ
    let f := value N j (w ξ) (q ξ)
    let g := value N (j+1) (w ξ) (q ξ)
    change ‖t⁻¹ • (f (x+t)-f x) - g x‖ ≤ ‖t‖
    have err := quadratic (scalar_deriv N j (w ξ) (q ξ)) (lip w q hw hq hj ξ) x (x+t)
    change ‖f (x+t)-f x-((x+t)-x) • g x‖ ≤ _ at err
    rw [add_sub_cancel_left] at err
    rw [show t⁻¹ • (f (x+t)-f x) - g x = t⁻¹ • (f (x+t)-f x-t • g x) by
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ ht, one_smul], norm_smul, norm_inv]
    exact (mul_le_mul_of_nonneg_left err (by positivity)).trans_eq (by field_simp [norm_ne_zero_iff.mpr ht])
  · exact (continuous_norm.tendsto' 0 0 (norm_zero)).mono_left nhdsWithin_le_nhds

theorem regularity {N m j : ℕ} (hj : j+m+1 ≤ N) :
    ContDiff ℝ m (jet w q cw cq hw hq N j (by omega)) := by
  induction m generalizing j with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    simp only [NNReal.coe_one,one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (fun ξ => lip w q hw hq (by omega) ξ y x)
  | succ m ih =>
    have hd := jet_deriv w q cw cq hw hq (j := j) (N := N) (by omega)
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show deriv (jet w q cw cq hw hq N j (by omega)) = jet w q cw cq hw hq N (j+1) (by omega)
      from funext fun x => (hd x).deriv]
    exact ih (by omega)

theorem jet_zero (N : ℕ) (x : ℝ) (ξ : G) :
    jet w q cw cq hw hq N 0 (Nat.zero_le _) x ξ =
      ((w ξ ^ N : ℝ)⁻¹ : ℝ) * Complex.exp ((x:ℂ) * (I*q ξ)) := by simp [jet,value]

#print axioms regularity
end
end AttackOnStokes.Bridges.CriticalDampedPhase
