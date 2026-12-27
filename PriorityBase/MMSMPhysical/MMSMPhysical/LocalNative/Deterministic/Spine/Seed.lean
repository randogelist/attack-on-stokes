import MMSMPhysical.LocalNative.Deterministic.Spine.Translations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Fourier translation on the smooth Bessel core. One extra order
realizes each direction and two extra orders control the remainder. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set Asymptotics
open scoped ENNReal Interval ContDiff Topology ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

namespace Translation
variable (P : ProductFacts M)

def exponent (M : Chart d Ω) (h : Fin d → ℝ) (k : Ω) : ℂ :=
  Complex.I * ((∑ j, M.k k j * h j : ℝ) : ℂ)

theorem exponent_add (M : Chart d Ω) (a h : Fin d → ℝ) (k : Ω) :
    exponent M (a+h) k = exponent M a k + exponent M h k := by
  simp only [exponent,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.ofReal_add]

include P in
theorem exponent_bound (h : Fin d → ℝ) (k : Ω) :
    ‖exponent M h k‖ ≤ (d : ℝ) * ‖h‖ * M.bessel k := by
  rw [exponent,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
  apply (norm_sum_le _ _).trans
  have hc (j : Fin d) : ‖M.k k j‖ ≤ M.bessel k := by
    have H := (PiLp.norm_apply_le (wave M k) j).trans
      ((P.radius k).le.trans (rho_le_bessel M k))
    simpa only [wave,PiLp.toLp_apply,Complex.norm_real] using H
  calc
    _ ≤ ∑ _j : Fin d, M.bessel k * ‖h‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hc j) (norm_le_pi_norm h j) (norm_nonneg _) (M.bessel_pos k).le
    _ = _ := by
      simp
      ring

def reduced (M : Chart d Ω) (h : Fin d → ℝ) (k : Ω) : ℂ :=
  exponent M h k / (M.bessel k : ℂ)

include P in
theorem reduced_symm (h : Fin d → ℝ) (k : Ω) :
    reduced M h (-k) = conj (reduced M h k) := by
  have he (j : Fin d) : M.k (-k) j = -M.k k j := by
    have H := congrArg (fun x : Fiber d => (x j).re) (P.odd k)
    simpa [wave] using H
  simp [reduced,exponent,Chart.bessel,M.even,he,neg_mul,Finset.sum_neg_distrib]

theorem reduced_mem (P : ProductFacts M) (h : Fin d → ℝ) : MemLp (reduced M h) ∞ M.μ := by
  have hm (j : Fin d) : Measurable (fun k => M.k k j) := by
    have H := Complex.continuous_re.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) j).measurable.comp P.measurable)
    simpa [wave,Function.comp_def] using H
  have hρ := M.meas
  have hme : Measurable (reduced M h) := by unfold reduced exponent Chart.bessel; fun_prop
  apply memLp_top_of_bound hme.aestronglyMeasurable ((d : ℝ) * ‖h‖)
  exact .of_forall fun k => by
    rw [reduced,norm_div,Complex.norm_real,Real.norm_of_nonneg (M.bessel_pos k).le,
      div_le_iff₀ (M.bessel_pos k)]
    exact exponent_bound P h k

def reducedRaw (h : Fin d → ℝ) : M.Full →L[ℝ] M.Full :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E := Fiber d)).holderL M.μ ∞ 2 2
    ((reduced_mem P h).toLp (reduced M h))

theorem reducedRaw_ae (h : Fin d → ℝ) (x : M.Full) :
    ∀ᵐ k ∂M.μ, reducedRaw P h x k = reduced M h k • x k := by
  have he := (ContinuousLinearMap.lsmul ℝ ℂ (E := Fiber d)).coeFn_holder
    (r := 2) ((reduced_mem P h).toLp (reduced M h)) x
  filter_upwards [he,(reduced_mem P h).coeFn_toLp] with k h₁ h₂
  exact h₁.trans (by rw [h₂]; rfl)

def reducedOp (h : Fin d → ℝ) : M.X →L[ℝ] M.X :=
  (reducedRaw P h).restrict (fun x hx => by
    have H := reducedRaw_ae P h x
    filter_upwards [hx,H,M.reflect H] with k g h₁ h₂
    rw [h₁,h₂,reduced_symm P]
    refine ⟨fun j => ?_,?_,fun hz => ?_⟩
    · simp [g.1 j]
    · simp only [PiLp.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (↑(M.k k _) : ℂ) (reduced M h k),← Finset.mul_sum,g.2.1,mul_zero]
    · rw [g.2.2 hz,smul_zero])

variable {x : M.X}

theorem order_ae (hx : x ∈ M.smoothCore) (h : Fin d → ℝ) (n : ℕ) :
    ∀ᵐ k ∂M.μ, (reducedOp P h (M.higher (n+1) x)).val k =
      M.bessel k ^ n • (exponent M h k • x.val k) := by
  have H : ∀ᵐ k ∂M.μ, (reducedOp P h (M.higher (n+1) x)).val k =
      reduced M h k • (M.higher (n+1) x).val k := reducedRaw_ae P h _
  filter_upwards [H,higher_spec M hx (n+1)] with k h₁ h₂
  rw [h₁,h₂,Chart.higherRaw,pow_succ,mul_smul,smul_comm (reduced M h k)]
  congr 1
  ext j : 1
  simp only [PiLp.smul_apply,Complex.real_smul,smul_eq_mul,reduced]
  rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (M.bessel_pos k).ne')]

theorem first_ae (hx : x ∈ M.smoothCore) (h : Fin d → ℝ) :
    ∀ᵐ k ∂M.μ, (reducedOp P h (M.higher 1 x)).val k = exponent M h k • x.val k := by
  simpa only [pow_zero,one_smul] using order_ae P hx h 0

theorem first_core (hx : x ∈ M.smoothCore) (h : Fin d → ℝ) :
    reducedOp P h (M.higher 1 x) ∈ M.smoothCore := by
  intro n
  refine ⟨reducedOp P h (M.higher (n+1) x),?_⟩
  filter_upwards [order_ae P hx h n,first_ae P hx h] with k h₁ h₂
  rw [h₁,Chart.higherRaw,h₂]

def tangentL (hx : x ∈ M.smoothCore) : (Fin d → ℝ) →ₗ[ℝ] M.X where
  toFun h := reducedOp P h (M.higher 1 x)
  map_add' a b := by
    apply Subtype.ext
    apply Lp.ext
    let u := reducedOp P a (M.higher 1 x)
    let v := reducedOp P b (M.higher 1 x)
    change ∀ᵐ k ∂M.μ, (reducedOp P (a+b) (M.higher 1 x)).val k = (u.val + v.val) k
    filter_upwards [first_ae P hx (a+b),Lp.coeFn_add u.val v.val,first_ae P hx a,
      first_ae P hx b] with k h₁ h₂ h₃ h₄
    rw [h₁,h₂,Pi.add_apply]
    dsimp only [u,v]
    rw [h₃,h₄,exponent_add,add_smul]
  map_smul' c a := by
    apply Subtype.ext
    apply Lp.ext
    let u := reducedOp P a (M.higher 1 x)
    change ∀ᵐ k ∂M.μ, (reducedOp P (c • a) (M.higher 1 x)).val k = (c • u.val) k
    filter_upwards [first_ae P hx (c • a),Lp.coeFn_smul c u.val,first_ae P hx a] with k h₁ h₂ h₃
    rw [h₁,h₂,Pi.smul_apply]
    dsimp only [u]
    have he : exponent M (c • a) k = c • exponent M a k := by
      have hh : (∑ j, M.k k j * (c • a) j) = c * ∑ j, M.k k j * a j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
      unfold exponent
      rw [hh,Complex.ofReal_mul,Complex.real_smul,mul_left_comm]
    rw [h₃,he,smul_assoc]

def tangent (hx : x ∈ M.smoothCore) : (Fin d → ℝ) →L[ℝ] M.X :=
  (tangentL P hx).toContinuousLinearMap

private theorem remainder (M : Chart d Ω) (a h : Fin d → ℝ) (k : Ω) :
    ‖χ M (a+h) k - χ M a k - χ M a k * exponent M h k‖ ≤ 3 * ‖exponent M h k‖^2 := by
  let z := exponent M h k
  have he : χ M (a+h) k = χ M a k * Complex.exp z :=
    (congrArg Complex.exp (exponent_add M a h k)).trans (Complex.exp_add _ _)
  rw [he,show χ M a k * Complex.exp z - χ M a k - χ M a k * exponent M h k =
      χ M a k * (Complex.exp z - 1 - z) by dsimp [z]; ring,
    norm_mul,unit,one_mul]
  change ‖Complex.exp z - 1 - z‖ ≤ 3 * ‖z‖^2
  by_cases hz : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le hz).trans (by nlinarith [sq_nonneg ‖z‖])
  have hu : ‖Complex.exp z‖ = 1 := unit M h k
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le (Complex.exp z) 1) (le_refl ‖z‖)).trans
  rw [hu,norm_one]
  nlinarith

theorem remainder_bound (hx : x ∈ M.smoothCore) (a h : Fin d → ℝ) :
    ‖op P (a+h) x - op P a x - op P a (tangent P hx h)‖ ≤
      (3 * ((d : ℝ) * ‖h‖)^2) * ‖M.higher 2 x‖ := by
  apply M.scale_bound _ _ (by positivity)
  let u := op P (a+h) x
  let v := op P a x
  let w := op P a (tangent P hx h)
  have he : ∀ᵐ k ∂M.μ, (tangent P hx h).val k = exponent M h k • x.val k := first_ae P hx h
  filter_upwards [Lp.coeFn_sub (u.val - v.val) w.val,Lp.coeFn_sub u.val v.val,
    op_ae P (a+h) x,op_ae P a x,op_ae P a (tangent P hx h),he,higher_spec M hx 2]
    with k h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change ‖((u.val - v.val) - w.val) k‖ ≤ _
  rw [h₁,Pi.sub_apply,h₂,Pi.sub_apply]
  dsimp only [u,v,w]
  rw [h₃,h₄,h₅,h₆,h₇,Chart.higherRaw,smul_smul,← sub_smul,← sub_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg (sq_nonneg _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (remainder M a h k).trans
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (exponent_bound P h k) 2)
    (by norm_num)

theorem orbit_deriv (hx : x ∈ M.smoothCore) (a : Fin d → ℝ) :
    HasFDerivAt (fun b => op P b x) ((op P a).comp (tangent P hx)) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  let c : ℝ := 3 * (d : ℝ)^2 * ‖M.higher 2 x‖
  have hc : Tendsto (fun h : Fin d → ℝ => c * ‖h‖) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun h : Fin d → ℝ => c * ‖h‖) :=
      continuous_const.mul continuous_norm
    simpa only [norm_zero, mul_zero] using hcont.tendsto 0
  filter_upwards [hc.eventually_lt_const hε] with h hh
  apply (remainder_bound P hx a h).trans
  calc
    _ = c * ‖h‖ * ‖h‖ := by dsimp only [c]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

/-- Every directional derivative is the orbit of another core vector. -/
theorem finite_order (n : ℕ) (x : M.X) (hx : x ∈ M.smoothCore) :
    ContDiff ℝ n (fun a => op P a x) := by
  induction n generalizing x with
  | zero => exact contDiff_zero.mpr (strong P x)
  | succ n ih =>
    change ContDiff ℝ ((n : ℕ∞ω) + 1) (fun a => op P a x)
    apply contDiff_succ_iff_fderiv_apply.mpr
    refine ⟨fun a => (orbit_deriv P hx a).differentiableAt,?_,?_⟩
    · simp
    · intro h
      have he : (fun a => fderiv ℝ (fun b => op P b x) a h) =
          fun a => op P a (tangent P hx h) := by
        funext a
        rw [(orbit_deriv P hx a).fderiv]
        rfl
      rw [he]
      exact ih _ (first_core P hx h)

end Translation

theorem smoothSeed (P : ProductFacts M) : Translation.SmoothSeed P := by
  intro x hx
  exact contDiff_infty.mpr (fun n => Translation.finite_order P n x hx)

end MMSMPhysical.LocalNative.Deterministic
end
