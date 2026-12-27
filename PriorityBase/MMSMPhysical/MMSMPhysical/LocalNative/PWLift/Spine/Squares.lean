import MMSMPhysical.LocalNative.Deterministic.main

/-! The reduced coordinate derivatives on the real Fourier carrier. -/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PWLift

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

def R (P : ProductFacts M) (i : Fin d) : M.X →L[ℝ] M.X :=
  Translation.reducedOp P (Pi.single i (1 : ℝ))

theorem R_ae (P : ProductFacts M) (i : Fin d) (x : M.X) :
    ∀ᵐ k ∂M.μ, (R P i x).val k =
      (Complex.I * ((M.k k i / M.bessel k : ℝ) : ℂ)) • x.val k := by
  have H : ∀ᵐ k ∂M.μ, (R P i x).val k =
      Translation.reduced M (Pi.single i 1) k • x.val k :=
    Translation.reducedRaw_ae P (Pi.single i 1) x.val
  filter_upwards [H] with k hk
  have he : (∑ j, M.k k j * (Pi.single i 1 : Fin d → ℝ) j) = M.k k i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hk,Translation.reduced,Translation.exponent,he,Complex.ofReal_div,mul_div_assoc]

theorem R_lower (P : ProductFacts M) (i : Fin d) (x : M.X) :
    R P i (M.lower x) = M.lower (R P i x) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [R_ae P i (M.lower x), M.lower_ae x, M.lower_ae (R P i x),
    R_ae P i x] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,smul_comm]

theorem R_op (P : ProductFacts M) (i : Fin d) (a : Fin d → ℝ) (x : M.X) :
    R P i (Translation.op P a x) = Translation.op P a (R P i x) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [R_ae P i (Translation.op P a x), Translation.op_ae P a x,
    Translation.op_ae P a (R P i x), R_ae P i x] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,smul_comm]

theorem R_sq_ae (P : ProductFacts M) (i : Fin d) (x : M.X) :
    ∀ᵐ k ∂M.μ, (R P i (R P i x)).val k =
      (-(M.k k i ^ 2 / M.bessel k ^ 2)) • x.val k := by
  filter_upwards [R_ae P i (R P i x),R_ae P i x] with k h₂ h₁
  rw [h₂,h₁,smul_smul]
  have h : (Complex.I * ((M.k k i / M.bessel k : ℝ) : ℂ)) *
      (Complex.I * ((M.k k i / M.bessel k : ℝ) : ℂ)) =
      ((-(M.k k i ^ 2 / M.bessel k ^ 2) : ℝ) : ℂ) := by
    rw [← div_pow,← pow_two,mul_pow,Complex.I_sq,Complex.ofReal_neg,
      Complex.ofReal_pow,neg_one_mul]
  rw [h]
  ext j : 1
  simp only [PiLp.smul_apply,Complex.real_smul,smul_eq_mul]

private theorem partial_sq (P : ProductFacts M) (x : M.X) (s : Finset (Fin d)) :
    ∀ᵐ k ∂M.μ, (∑ i ∈ s, R P i (R P i x)).val k =
      (-((∑ i ∈ s, M.k k i ^ 2) / M.bessel k ^ 2)) • x.val k := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := Fiber d) (p := 2) (μ := M.μ)] with k hk
    simp only [Finset.sum_empty,zero_div,neg_zero,zero_smul]
    exact hk
  | @insert i s hi ih =>
    let u := R P i (R P i x)
    let v := ∑ j ∈ s, R P j (R P j x)
    filter_upwards [Lp.coeFn_add u.val v.val, R_sq_ae P i x, ih] with k hadd hu hv
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change (u.val + v.val) k = _
    rw [hadd, Pi.add_apply]
    dsimp only [u,v]
    rw [hu,hv,← add_smul,add_div]
    congr 1
    ring

theorem sum_R_sq (P : ProductFacts M) (x : M.X) :
    ∑ i, R P i (R P i x) = twice M x - x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [partial_sq P x Finset.univ, Lp.coeFn_sub (twice M x).val x.val,
    M.lower_ae (M.lower x), M.lower_ae x] with k hs hsub h₂ h₁
  have hr : M.ρ k ^ 2 = ∑ j, M.k k j ^ 2 := by
    rw [← P.radius,EuclideanSpace.norm_sq_eq]
    simp only [wave,PiLp.toLp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hb : M.bessel k ^ 2 = 1 + M.ρ k ^ 2 := by
    rw [Chart.bessel,Real.sq_sqrt (show 0 ≤ 1 + M.ρ k ^ 2 by positivity)]
  have he : -(M.ρ k ^ 2 / M.bessel k ^ 2) = (M.bessel k)⁻¹ * (M.bessel k)⁻¹ - 1 := by
    have hn := (M.bessel_pos k).ne'
    field_simp
    linarith
  change _ = ((twice M x).val - x.val) k
  rw [hs,hsub,Pi.sub_apply,← hr,he]
  change _ = (M.lower (M.lower x)).val k - x.val k
  rw [h₂,h₁,smul_smul,sub_smul,one_smul]

end MMSMPhysical.LocalNative.Deterministic.PWLift
end
