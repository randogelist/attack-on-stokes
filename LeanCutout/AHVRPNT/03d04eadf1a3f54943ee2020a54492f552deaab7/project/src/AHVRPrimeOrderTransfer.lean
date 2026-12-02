import AHVRPrimeMultiplicity

/-! On the critical line the primitive completion differs from the Dirichlet
L-function by a nonvanishing analytic factor. The two have equal analytic
order there, including at the central point and at multiple zeros. -/

noncomputable section
open Complex Filter Set
open scoped Topology

namespace AHVR.PrimeReconstruction

private theorem order_of_analytic_unit {L F U : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hU : AnalyticAt ℂ U z) (hn : U z ≠ 0)
    (he : L =ᶠ[𝓝 z] F * U) : analyticOrderNatAt L z = analyticOrderNatAt F z := by
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hF hU,
    hU.analyticOrderAt_eq_zero.mpr hn, add_zero]

private theorem gammaFactor_inv_analytic {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) :
    AnalyticAt ℂ (fun s => (χ.gammaFactor s)⁻¹) z := by
  rcases χ.even_or_odd with he | ho
  · simpa only [he.gammaFactor_def] using Complex.differentiable_Gammaℝ_inv.analyticAt z
  · have h := (Complex.differentiable_Gammaℝ_inv.comp
        (differentiable_id.add_const (1 : ℂ))).analyticAt z
    simpa only [ho.gammaFactor_def, Function.comp_def, id_eq] using h

theorem lFunction_order_eq_multiplicity {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    analyticOrderNatAt χ.LFunction ρ = multiplicity χ ρ.im := by
  classical
  have hpt : criticalPoint ρ.im = ρ := by
    apply Complex.ext
    · simpa [criticalPoint, Complex.mul_re] using hρ.symm
    · exact criticalPoint_im ρ.im
  rw [multiplicity, hpt]
  have hpos : 0 < ρ.re := by rw [hρ]; norm_num
  have h1 : ρ ≠ 1 := by rintro rfl; norm_num at hρ
  have hQ : Differentiable ℂ (fun z : ℂ => (q : ℂ) ^ (z / 2)) :=
    (differentiable_id.div_const (2 : ℂ)).const_cpow (.inl (NeZero.ne (q : ℂ)))
  have hP : AnalyticAt ℂ (fun z => Character.poleFactor q z) ρ := by
    unfold Character.poleFactor
    split_ifs <;> fun_prop
  have hΓ : AnalyticAt ℂ (fun z => χ.gammaFactor z) ρ := by
    simpa only [Pi.inv_def, inv_inv] using
      (gammaFactor_inv_analytic χ ρ).inv (inv_ne_zero (Character.gammaFactor_ne_zero χ hpos))
  have hA : AnalyticAt ℂ (Character.completionFactor χ) ρ := (hP.mul (hQ.analyticAt ρ)).mul hΓ
  have hA0 := Character.completionFactor_ne_zero χ hpos h1
  refine order_of_analytic_unit (U := fun z => (Character.completionFactor χ z)⁻¹)
    ((Character.completion_differentiable χ).analyticAt ρ) (hA.inv hA0) (inv_ne_zero hA0) ?_
  have hU : {s : ℂ | 0 < s.re} ∈ 𝓝 ρ := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos
  filter_upwards [hU, IsOpen.mem_nhds isOpen_compl_singleton h1] with s hs hs1
  rw [Pi.mul_apply, Character.completion_eq_factor_mul_LFunction χ hp hs hs1,
    mul_right_comm, mul_inv_cancel₀ (Character.completionFactor_ne_zero χ hs hs1), one_mul]

end AHVR.PrimeReconstruction
