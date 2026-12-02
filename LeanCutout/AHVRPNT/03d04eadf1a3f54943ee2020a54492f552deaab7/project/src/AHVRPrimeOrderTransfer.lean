import AHVRPrimeZeros
import RiemannHypothesis.Xi.RiemannHypothesisBridge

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

private theorem gammaFactor_nonzero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) : χ.gammaFactor z ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hz
  · rw [ho.gammaFactor_def]
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    rw [Complex.add_re, Complex.one_re]
    linarith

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
  have h0 := Complex.ne_zero_of_re_pos hpos
  have h1 : ρ ≠ 1 := by rintro rfl; norm_num at hρ
  have hUpos : {s : ℂ | 0 < s.re} ∈ 𝓝 ρ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos
  by_cases hc : χ = 1
  · subst χ
    have hq : q = 1 := by
      have h := (DirichletCharacter.isPrimitive_def _).mp hp
      rwa [DirichletCharacter.conductor_one, eq_comm] at h
    subst q
    let P := fun s : ℂ => (1 / 2 : ℂ) * s * (s - 1)
    have hP : AnalyticAt ℂ P ρ :=
      (analyticAt_const.mul analyticAt_id).mul (analyticAt_id.sub analyticAt_const)
    have hP0 : P ρ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h0) (sub_ne_zero.mpr h1)
    refine order_of_analytic_unit
      (U := fun s : ℂ => (P s)⁻¹ * (Gammaℝ s)⁻¹)
      ((Character.completion_differentiable _).analyticAt ρ)
      ((hP.inv hP0).mul (Complex.differentiable_Gammaℝ_inv.analyticAt ρ))
      (mul_ne_zero (inv_ne_zero hP0) (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hpos))) ?_
    filter_upwards [hUpos, eventually_ne_nhds h1] with s hs hs1
    have hsG := Complex.Gammaℝ_ne_zero_of_re_pos (show 0 < s.re from hs)
    have hs0 := Complex.ne_zero_of_re_pos (show 0 < s.re from hs)
    change (1 : DirichletCharacter ℂ 1).LFunction s =
      Character.completion (1 : DirichletCharacter ℂ 1) s * ((P s)⁻¹ * (Gammaℝ s)⁻¹)
    rw [DirichletCharacter.LFunction_modOne_eq, Character.completion, if_pos rfl,
      OverflowResidueRH.entireRiemannXi_eq_completedRiemannZeta hs0 hs1,
      OverflowResidueRH.completedRiemannZeta_eq_GammaReal_mul_riemannZeta hs0 hsG]
    dsimp only [P]
    field_simp [hs0, sub_ne_zero.mpr hs1, hsG] <;> ring
  · let Q := fun s : ℂ => (q : ℂ) ^ (s / 2)
    have hq : (q : ℂ) ≠ 0 := NeZero.ne _
    have hQ : Differentiable ℂ Q :=
      (differentiable_id.div_const (2 : ℂ)).const_cpow (.inl hq)
    have hQ0 (z : ℂ) : Q z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
    refine order_of_analytic_unit
      (U := fun s : ℂ => (Q s)⁻¹ * (χ.gammaFactor s)⁻¹)
      ((Character.completion_differentiable χ).analyticAt ρ)
      (((hQ.analyticAt ρ).inv (hQ0 ρ)).mul (gammaFactor_inv_analytic χ ρ))
      (mul_ne_zero (inv_ne_zero (hQ0 ρ)) (inv_ne_zero (gammaFactor_nonzero χ hpos))) ?_
    filter_upwards [hUpos] with s hs
    have hs0 := Complex.ne_zero_of_re_pos (show 0 < s.re from hs)
    change χ.LFunction s = Character.completion χ s * ((Q s)⁻¹ * (χ.gammaFactor s)⁻¹)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl hs0),
      Character.completion, if_neg hc, div_eq_mul_inv]
    change _ = (Q s * χ.completedLFunction s) * ((Q s)⁻¹ * (χ.gammaFactor s)⁻¹)
    rw [mul_mul_mul_comm (Q s), mul_inv_cancel₀ (hQ0 s), one_mul]

end AHVR.PrimeReconstruction
