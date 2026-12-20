import FRONTIER_WITNESS.Spine.DFT
import FRONTIER_WITNESS.Spine.Series
import Mathlib.Analysis.Real.Pi.Bounds

/-! A centered frequency expansion for the moving sample matrix.
All matrix norms in this file are Euclidean operator norms. -/
noncomputable section
namespace FrontierWitness
open scoped Matrix Matrix.Norms.L2Operator

def frame {d : ℕ} (X : ℝ) (r : Fin d → ℕ) :=
  fourier (fun j => coord X (r j))

variable {d : ℕ}

private def rowPhase (d : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (↑(Real.pi * ((d : ℝ)-1) * u) * Complex.I)

private def frequency (j : Fin d) : ℂ :=
  ↑(Real.pi * (2 * (j.val : ℝ) - ((d : ℝ) - 1))) * Complex.I

private lemma unit_phase (u : ℝ) :
    star (rowPhase d u) * rowPhase d u = 1 := by
  simp only [rowPhase, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  rw [mul_neg, neg_add_cancel, Complex.exp_zero]

private def reference (s δ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => rowPhase d (δ i) * fourier s i j

private lemma reference_unitary [NeZero d] (u : ℝ) (δ : Fin d → ℝ) :
    (reference (grid d u) δ)ᴴ * reference (grid d u) δ = 1 := by
  refine Eq.trans ?_ (gram_grid d u)
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reference, Matrix.of_apply, star_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← mul_assoc (star (rowPhase d (δ k))), unit_phase, one_mul]

private lemma phase_combine (z x y w : ℂ) :
    Complex.exp x * (z * Complex.exp y) * Complex.exp w = z * Complex.exp (x+y+w) := by
  rw [Complex.exp_add, Complex.exp_add]
  ring

private lemma separate_phase (s t : Fin d → ℝ) (i j : Fin d) :
    fourier t i j =
      reference s (fun k => t k - s k) i j *
        Complex.exp (↑(t i - s i) * frequency j) := by
  simp only [fourier, reference, rowPhase, frequency, Matrix.of_apply]
  rw [phase_combine]
  apply congrArg (fun z : ℂ => (↑(Real.sqrt (d : ℝ)) : ℂ)⁻¹ * Complex.exp z)
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
    Complex.ofReal_one, Complex.ofReal_natCast]
  ring

private lemma frequency_le (j : Fin d) :
    ‖frequency j‖ ≤ Real.pi * ((d : ℝ)-1) := by
  have hj : (j.val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have h0 := Nat.cast_nonneg (α := ℝ) j.val
  rw [frequency, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) Real.pi_pos.le

def drift (d : ℕ) (ε : ℝ) : ℝ := ε / 2 * (Real.pi * ((d : ℝ)-1))

lemma drift_nonneg [NeZero d] {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ drift d ε := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from Nat.pos_of_ne_zero (NeZero.ne d))
  unfold drift
  exact mul_nonneg (by positivity) (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hd))

/-- The factor on the right is (1-b)⁻² - 1, for b = drift d ε. -/
theorem gram_error [NeZero d] {t : Fin d → ℝ} {ε : ℝ} (hc : InCells ε t)
    (hε : 0 ≤ ε) (hb : drift d ε < 1) :
    ‖(fourier t)ᴴ * fourier t - 1‖ ≤ (1 - drift d ε)⁻¹ ^ 2 - 1 := by
  let s := grid d (ε / 2)
  let δ : Fin d → ℝ := fun i => t i - s i
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from Nat.pos_of_ne_zero (NeZero.ne d))
  have hz (i : Fin d) : ‖(δ i : ℂ)‖ ≤ ε/2 := by
    obtain ⟨hl, hr⟩ := hc i
    rw [Complex.norm_real, Real.norm_eq_abs]
    change |t i - ((i.val : ℝ) / d + ε/2)| ≤ ε/2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hu := reference_unitary (ε/2) δ
  have herr : ‖fourier t - reference s δ‖ ≤ (1 - drift d ε)⁻¹ - 1 :=
    fourier_error_bound (reference s δ) (fourier t) (fun i => (δ i : ℂ)) frequency
      (unitary_norm hu) (by positivity : 0 ≤ ε/2)
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hd)) hz frequency_le
      (separate_phase s t) hb
  exact (gram_perturbation hu herr).trans_eq (by ring)

theorem gram_error_16 {t : Fin 16 → ℝ} (hc : InCells (1/16384) t) :
    ‖(fourier t)ᴴ * fourier t - 1‖ ≤ 3 / 1000 := by
  have hb : drift 16 (1/16384) ≤ 29 / 20000 := by
    unfold drift
    norm_num <;> linarith only [Real.pi_lt_d2]
  refine (gram_error hc (by norm_num) (by linarith)).trans ?_
  have hi : (1 - drift 16 (1/16384))⁻¹ ≤ ((1 : ℝ) - 29 / 20000)⁻¹ := by
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hn : 0 ≤ (1 - drift 16 (1/16384))⁻¹ := inv_nonneg.mpr (by linarith)
  exact (sub_le_sub (pow_le_pow_left₀ hn hi 2) (le_refl (1:ℝ))).trans (by norm_num)

/-- A convenient linear bound in the small-deformation range. -/
theorem gram_error_linear [NeZero d] {t : Fin d → ℝ} {ε : ℝ}
    (hc : InCells ε t) (hε : 0 ≤ ε) (hb : drift d ε ≤ 1 / 2) :
    ‖(fourier t)ᴴ * fourier t - 1‖ ≤ 8 * drift d ε := by
  refine (gram_error hc hε (by linarith)).trans ?_
  have hn : 0 ≤ drift d ε := drift_nonneg hε
  have hs : (1 - drift d ε)⁻¹ ≤ 1 + 2 * drift d ε := by
    rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - drift d ε)]
    nlinarith only [mul_nonneg hn (sub_nonneg.mpr hb)]
  have hi : 0 ≤ (1 - drift d ε)⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith only [hn, pow_le_pow_left₀ hi hs 2, mul_nonneg hn (sub_nonneg.mpr hb)]

end FrontierWitness
end
