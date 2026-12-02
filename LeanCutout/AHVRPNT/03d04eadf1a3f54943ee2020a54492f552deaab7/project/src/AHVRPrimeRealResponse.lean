import AHVRChart
import AHVRPrimeEulerIdentity
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.LogDerivBoundRight
import AHVRPrimeRealDigamma

/-! Uniform upper control of the completed character response on the positive
real ray. Absolute convergence controls the Dirichlet term and log-convexity of
Gamma controls the archimedean term. -/

noncomputable section

namespace AHVR.PrimeReconstruction

/-- For a fixed primitive character the real-axis response grows at most
logarithmically in its displacement from the critical line. -/
theorem characterResponse_real_axis_upper {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 2 ≤ a →
      (characterResponse χ (chart a 0)).re ≤ C * (1 + Real.log a) := by
  classical
  let A := |Real.log ((q : ℝ) / Real.pi)|
  obtain ⟨B, hB, hbound⟩ := GlobalTheory.GoodHeight.exists_bound_right
  have hA : 0 ≤ A := abs_nonneg _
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
  have hd : (logDeriv Complex.Gamma (u : ℂ)).re ≤ Real.log a :=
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
    (Complex.re_le_norm _).trans (hbound q χ (σ : ℂ) hσ)
  have hc : Real.log ((q : ℝ) / Real.pi) ≤ A := le_abs_self _
  have hlog : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hprod : 0 ≤ (A + B + 2) * Real.log a := mul_nonneg (by linarith) hlog
  have hchart : chart a 0 = (σ : ℂ) := rfl
  rw [hchart, characterResponse_euler χ hp (show 1 < (σ : ℂ).re by change (1 : ℝ) < σ; linarith)]
  simp only [completionCorrection, hkc, harg, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re]
  nlinarith only [hpole₀, hpole₁, hd, hdir, hc, hA, hlog, hprod]

end AHVR.PrimeReconstruction
