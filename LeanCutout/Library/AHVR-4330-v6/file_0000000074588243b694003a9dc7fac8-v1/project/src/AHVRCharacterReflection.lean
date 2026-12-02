import AHVRCharacter
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Conjugation of the actual primitive completion and the unsymmetrized
logarithmic-derivative reflection. The identity theorem is applied after
checking termwise conjugation on the absolutely convergent half-plane. -/

noncomputable section

open Complex Filter
open scoped ComplexConjugate Topology

namespace AHVR.Character

variable {N : ℕ} [NeZero N]

private theorem real_cpow_conjugate (x : ℝ) (hx : 0 ≤ x) (s : ℂ) :
    (x : ℂ) ^ conj s = conj ((x : ℂ) ^ s) := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx]
    exact Real.pi_pos.ne
  simpa only [Complex.conj_ofReal] using Complex.cpow_conj (x : ℂ) s harg

private theorem nat_cpow_conjugate (m : ℕ) (s : ℂ) :
    (m : ℂ) ^ conj s = conj ((m : ℂ) ^ s) := by
  simpa using real_cpow_conjugate m (Nat.cast_nonneg m) s

private theorem gammaR_conjugate (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have h := real_cpow_conjugate Real.pi Real.pi_pos.le (-s / 2)
  rw [Gammaℝ_def, Gammaℝ_def, map_mul]
  congr 1
  · simpa only [map_div₀, map_neg, map_ofNat] using h
  · simpa only [map_div₀, map_ofNat] using Gamma_conj (s / 2)

private theorem gamma_conjugate (χ : DirichletCharacter ℂ N) (s : ℂ) :
    DirichletCharacter.gammaFactor χ⁻¹ (conj s) = conj (DirichletCharacter.gammaFactor χ s) := by
  rcases χ.even_or_odd with he | ho
  · have hei : (χ⁻¹).Even := by
      change χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from he, inv_one]
    rw [hei.gammaFactor_def, he.gammaFactor_def, gammaR_conjugate]
  · have hoi : (χ⁻¹).Odd := by
      change χ⁻¹ (-1) = -1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from ho]
      simp
    rw [hoi.gammaFactor_def, ho.gammaFactor_def]
    simpa using gammaR_conjugate (s + 1)

private theorem gamma_ne_zero (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [ho.gammaFactor_def]
    apply Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith

private theorem completion_as_series (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) : completion χ s =
    (N : ℂ) ^ (s / 2) * (LSeries (fun n : ℕ => χ n) s * DirichletCharacter.gammaFactor χ s) := by
  classical
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hv := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl hs0)
  have hm := (eq_div_iff (gamma_ne_zero χ (zero_lt_one.trans hs))).mp hv
  simpa only [completion, if_neg hχ, DirichletCharacter.LFunction_eq_LSeries χ hs] using
    congrArg (fun w : ℂ => (N : ℂ) ^ (s / 2) * w) hm.symm

private theorem series_conjugate (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LSeries (fun n : ℕ => χ⁻¹ n) (conj s) = conj (LSeries (fun n : ℕ => χ n) s) := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · have hc : conj (χ (n : ZMod N)) = χ⁻¹ (n : ZMod N) := MulChar.star_apply' χ _
    simp only [LSeries.term, if_neg hn, map_div₀, hc, nat_cpow_conjugate]

private theorem completion_principal :
    completion (1 : DirichletCharacter ℂ N) = OverflowResidueRH.entireRiemannXi := by
  classical
  funext s
  simp [completion]

/-- Inverse character is complex conjugation on the whole normalized entire function. -/
theorem completion_inverse_eq_conjugate (χ : DirichletCharacter ℂ N) :
    completion χ⁻¹ = conj ∘ completion χ ∘ conj := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    funext s
    simp only [inv_one, completion_principal, Function.comp_apply]
    have h : OverflowResidueRH.entireRiemannXi (conj s) =
        conj (OverflowResidueRH.entireRiemannXi s) :=
      OverflowResidueRH.EntireXi.schwarzReflection_holds s
    simpa only [Complex.conj_conj] using (congrArg conj h).symm
  · have hi : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
    have hg : Differentiable ℂ (conj ∘ completion χ ∘ conj) := fun s =>
      differentiableAt_conj_conj_iff.mpr (completion_differentiable χ _)
    apply AnalyticOnNhd.eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr (completion_differentiable χ⁻¹))
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg) (z₀ := (2 : ℂ))
    have U : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [U] with s hs
    change 1 < s.re at hs
    change completion χ⁻¹ s = conj (completion χ (conj s))
    have hc : 1 < (conj s).re := hs
    have hpow : (N : ℂ) ^ (s / 2) = conj ((N : ℂ) ^ ((conj s) / 2)) := by
      simpa only [map_div₀, map_ofNat, Complex.conj_conj] using
        nat_cpow_conjugate N ((conj s) / 2)
    have hL := series_conjugate χ (conj s)
    have hG := gamma_conjugate χ (conj s)
    simp only [Complex.conj_conj] at hL hG
    rw [completion_as_series χ⁻¹ hi hs, completion_as_series χ hχ hc,
      hpow, hL, hG, map_mul, map_mul]

private theorem primitive_one_level {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive)
    (hχ : χ = 1) : N = 1 := by
  subst χ
  have h := (DirichletCharacter.isPrimitive_def _).mp hprim
  rwa [DirichletCharacter.conductor_one, eq_comm] at h

theorem completion_one_sub (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (s : ℂ) :
    completion χ (1 - s) = χ.rootNumber * completion χ⁻¹ s := by
  classical
  by_cases hχ : χ = 1
  · have hN := primitive_one_level hprim hχ
    subst N
    subst χ
    simp only [inv_one, completion_principal, DirichletCharacter.rootNumber_modOne,
      one_mul, OverflowResidueRH.entireRiemannXi_one_sub]
  · exact completion_one_sub_nonprincipal hprim hχ s

private theorem primitive_rootNumber_ne_zero (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) :
    χ.rootNumber ≠ 0 := by
  intro h
  have hz := completion_one_sub χ hprim (-1)
  rw [h, zero_mul] at hz
  exact completion_ne_zero_right χ (by norm_num : (1/2:ℝ) < (1 - (-1 : ℂ)).re) hz

/-- Every zero of the normalized primitive entire completion, anywhere in ℂ,
lies on the critical line. Reflection reduces the left half-plane to the
compact GRH nonvanishing theorem on the right. -/
theorem completion_zero_on_line (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    {s : ℂ} (hz : completion χ s = 0) : s.re = 1 / 2 := by
  rcases lt_trichotomy s.re (1 / 2) with hs | hs | hs
  · have hi : (χ⁻¹).IsPrimitive := by
      change DirichletCharacter.conductor (χ⁻¹) = N
      rw [DirichletCharacter.conductor_inv]
      exact hprim
    have hzero := completion_one_sub χ⁻¹ hi s
    simp only [inv_inv, hz, mul_zero] at hzero
    have hr : (1 / 2 : ℝ) < (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact False.elim (completion_ne_zero_right χ⁻¹ hr hzero)
  · exact hs
  · exact False.elim (completion_ne_zero_right χ hs hz)

/-- Normalized arithmetic functional equation for the logarithmic derivative,
including away from the critical strip. The character on both sides is χ. -/
theorem logDerivative_reflection (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (τ a : ℝ) (_ha : 0 < a) :
    (deriv (completion χ) (point τ (-a)) / completion χ (point τ (-a))).re =
      -(deriv (completion χ) (point τ a) / completion χ (point τ a)).re := by
  let w := conj (point τ a)
  have hw : 1 - w = point τ (-a) := by
    apply Complex.ext <;> simp [w, point] <;> ring
  have hfun : (fun t : ℂ => completion χ (1 - t)) =
      (fun t : ℂ => χ.rootNumber * completion χ⁻¹ t) := funext (completion_one_sub χ hprim)
  have hder : -deriv (completion χ) (1 - w) = χ.rootNumber * deriv (completion χ⁻¹) w := calc
    _ = deriv (fun t : ℂ => completion χ (1 - t)) w :=
      (deriv_comp_const_sub (completion χ) (1 : ℂ) w).symm
    _ = deriv (fun t : ℂ => χ.rootNumber * completion χ⁻¹ t) w :=
      congrArg (fun f : ℂ → ℂ => deriv f w) hfun
    _ = _ := deriv_const_mul χ.rootNumber (completion_differentiable χ⁻¹ w)
  have hfD : deriv (completion χ) (1 - w) =
      -(χ.rootNumber * deriv (completion χ⁻¹) w) := neg_eq_iff_eq_neg.mp hder
  rw [← hw, hfD, completion_one_sub χ hprim w, neg_div,
    mul_div_mul_left _ _ (primitive_rootNumber_ne_zero χ hprim), completion_inverse_eq_conjugate χ,
    deriv_conj_conj]
  simp only [Function.comp_apply, w, Complex.conj_conj, Complex.neg_re, ← map_div₀, Complex.conj_re]

end AHVR.Character
