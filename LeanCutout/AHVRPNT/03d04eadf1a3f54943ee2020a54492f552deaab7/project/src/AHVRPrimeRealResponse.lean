import AHVRHadamard
import AHVRPrimeEuler
import AHVRPrimeRealDigamma

/-! Uniform upper control of the completed character response on the positive
real ray. Absolute convergence controls the Dirichlet term and log-convexity of
Gamma controls the archimedean term. -/

noncomputable section

namespace AHVR.PrimeReconstruction

private theorem norm_logDerivative_le_at_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs2 : 2 ≤ s.re) :
    ‖deriv χ.LFunction s / χ.LFunction s‖ ≤
      ∑' n : ℕ, ‖LSeries.term (twistCoeff χ) 2 n‖ := by
  have hs : 1 < s.re := by linarith
  have habs (w : ℂ) (hw : 1 < w.re) :
      Summable (fun n : ℕ => ‖LSeries.term (twistCoeff χ) w n‖) := by
    apply summable_norm_iff.mpr
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hw
  have hL : LSeries (twistCoeff χ) s = -(deriv χ.LFunction s / χ.LFunction s) := by
    rw [← neg_div, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  have hcompare : (2 : ℂ).re ≤ s.re := by simpa using hs2
  calc
    ‖deriv χ.LFunction s / χ.LFunction s‖ = ‖LSeries (twistCoeff χ) s‖ := by rw [hL, norm_neg]
    _ ≤ ∑' n : ℕ, ‖LSeries.term (twistCoeff χ) s n‖ := norm_tsum_le_tsum_norm (habs s hs)
    _ ≤ ∑' n : ℕ, ‖LSeries.term (twistCoeff χ) 2 n‖ :=
      (habs s hs).tsum_le_tsum (LSeries.norm_term_le_of_re_le_re _ hcompare) (habs 2 (by norm_num))

/-- For a fixed primitive character the real-axis response grows at most
logarithmically in its displacement from the critical line. -/
theorem characterResponse_real_axis_upper {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 2 ≤ a →
      (characterResponse χ (chart a 0)).re ≤ C * (1 + Real.log a) := by
  classical
  let A := |Real.log ((q : ℝ) / Real.pi)|
  let B := ∑' n : ℕ, ‖LSeries.term (twistCoeff χ) 2 n‖
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨A + B + 3, by linarith, ?_⟩
  intro a ha
  let σ : ℝ := 1 / 2 + a
  let k : ℝ := if χ.Even then 0 else 1
  let u : ℝ := (σ + k) / 2
  have hσ : (2 : ℝ) ≤ σ := by dsimp [σ]; linarith
  have hk₀ : 0 ≤ k := by dsimp [k]; split <;> norm_num
  have hk₁ : k ≤ 1 := by dsimp [k]; split <;> norm_num
  have hu : 0 < u := by dsimp [u]; linarith
  have hua : u ≤ a := by dsimp [u, σ]; linarith
  have hkc : (if χ.Even then (0 : ℂ) else 1) = (k : ℂ) := by
    by_cases he : χ.Even <;> simp [k, he]
  have harg : ((σ : ℂ) + (k : ℂ)) / 2 = (u : ℂ) := by
    simp [u, Complex.ofReal_div]
  have hd : (Complex.digamma (u : ℂ)).re ≤ Real.log a :=
    (digamma_re_ofReal_le_log hu).trans (Real.log_le_log hu hua)
  have hpole₀ : (if q = 1 then (σ : ℂ)⁻¹ else 0).re ≤ 1 := by
    by_cases hq : q = 1
    · rw [if_pos hq, ← Complex.ofReal_inv, Complex.ofReal_re]
      exact inv_le_one_of_one_le₀ (by linarith)
    · simp [hq]
  have hpole₁ : (if q = 1 then 1 / ((σ : ℂ) - 1) else 0).re ≤ 1 := by
    by_cases hq : q = 1
    · have heq : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by simp
      rw [if_pos hq, one_div, heq, ← Complex.ofReal_inv, Complex.ofReal_re]
      exact inv_le_one_of_one_le₀ (by linarith)
    · simp [hq]
  have hdir : (deriv χ.LFunction (σ : ℂ) / χ.LFunction (σ : ℂ)).re ≤ B :=
    (Complex.re_le_norm _).trans (norm_logDerivative_le_at_two χ (s := (σ : ℂ)) hσ)
  have hc : Real.log ((q : ℝ) / Real.pi) ≤ A := le_abs_self _
  have hlog : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hprod : 0 ≤ (A + B + 2) * Real.log a := mul_nonneg (by linarith) hlog
  have hchart : chart a 0 = (σ : ℂ) := rfl
  rw [hchart, characterResponse_euler χ hp (show 1 < (σ : ℂ).re by change (1 : ℝ) < σ; linarith)]
  simp only [completionCorrection, hkc, harg, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re]
  nlinarith only [hpole₀, hpole₁, hd, hdir, hc, hA, hlog, hprod]

end AHVR.PrimeReconstruction
