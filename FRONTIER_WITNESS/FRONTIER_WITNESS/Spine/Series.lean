import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spectral operator norm bound for a separable phase perturbation. -/
noncomputable section
namespace FrontierWitness
open Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

variable {d : ℕ}

private def expTerm (U : Matrix (Fin d) (Fin d) ℂ) (z w : Fin d → ℂ) (n : ℕ) :=
  Matrix.diagonal (fun j => z j ^ n) * U *
    Matrix.diagonal (fun m => w m ^ n / (n.factorial : ℂ))

private lemma expTerm_apply (U : Matrix (Fin d) (Fin d) ℂ) (z w : Fin d → ℂ)
    (n : ℕ) (j m : Fin d) :
    expTerm U z w n j m = U j m * ((z j * w m)^n / (n.factorial : ℂ)) := by
  rw [expTerm, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_pow]
  ring

private lemma expTerm_zero (U : Matrix (Fin d) (Fin d) ℂ) (z w : Fin d → ℂ) :
    expTerm U z w 0 = U := by
  apply Matrix.ext
  intro i j
  simp [expTerm_apply]

private lemma expTerm_total (U V : Matrix (Fin d) (Fin d) ℂ) (z w : Fin d → ℂ)
    (h : ∀ i j, V i j = U i j * Complex.exp (z i * w j)) :
    HasSum (expTerm U z w) V := by
  classical
  change Tendsto (fun S : Finset ℕ => fun i j => (∑ n ∈ S, expTerm U z w n) i j)
    atTop (𝓝 (fun i j => V i j))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hi : HasSum (fun n : ℕ => U i j * ((z i * w j)^n / (n.factorial : ℂ)))
      (V i j) := by
    rw [h i j, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (z i * w j)).mul_left (U i j)
  simp only [Matrix.sum_apply, expTerm_apply]
  exact hi

private lemma expTerm_bound (U : Matrix (Fin d) (Fin d) ℂ) (z w : Fin d → ℂ)
    (hu : ‖U‖ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ∀ j, ‖z j‖ ≤ a) (hw : ∀ j, ‖w j‖ ≤ b) (n : ℕ) :
    ‖expTerm U z w n‖ ≤ (a*b)^n := by
  have hl : ‖Matrix.diagonal (fun j => z j ^ n)‖ ≤ a^n := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (pow_nonneg ha n)]
    intro j
    change ‖z j ^ n‖ ≤ a^n
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz j) n
  have hr : ‖Matrix.diagonal (fun m => w m ^ n / (n.factorial : ℂ))‖ ≤ b^n := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (pow_nonneg hb n)]
    intro m
    change ‖w m ^ n / (n.factorial : ℂ)‖ ≤ b^n
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hfac : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n)
    exact (div_le_self (pow_nonneg (norm_nonneg _) _) hfac).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hw m) n)
  unfold expTerm
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have hl' : ‖Matrix.diagonal (fun j => z j ^ n) * U‖ ≤ a^n :=
    (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hl hu (norm_nonneg _) (pow_nonneg ha n)).trans (mul_one _).le)
  rw [mul_pow]
  exact mul_le_mul hl' hr (norm_nonneg _) (pow_nonneg ha n)

lemma fourier_error_bound (U V : Matrix (Fin d) (Fin d) ℂ) (z w : Fin d → ℂ)
    (hu : ‖U‖ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ∀ j, ‖z j‖ ≤ a) (hw : ∀ j, ‖w j‖ ≤ b)
    (h : ∀ i j, V i j = U i j * Complex.exp (z i * w j)) (hab : a*b < 1) :
    ‖V - U‖ ≤ (1 - a*b)⁻¹ - 1 := by
  have h₁ := (hasSum_nat_add_iff' (f := expTerm U z w) 1).mpr (expTerm_total U V z w h)
  have h₂ := (hasSum_nat_add_iff' (f := fun n : ℕ => (a*b)^n) 1).mpr
    (hasSum_geometric_of_lt_one (mul_nonneg ha hb) hab)
  rw [Finset.sum_range_one, expTerm_zero] at h₁
  rw [Finset.sum_range_one, pow_zero] at h₂
  exact h₁.norm_le_of_bounded h₂ fun n => expTerm_bound U z w hu ha hb hz hw (n+1)

lemma unitary_norm [NeZero d] {U : Matrix (Fin d) (Fin d) ℂ} (h : Uᴴ * U = 1) :
    ‖U‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ = 1 := by
    rw [Matrix.cstar_norm_def, map_one, norm_one]
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [h, h1] at hs
  nlinarith [norm_nonneg U]

lemma gram_perturbation [NeZero d] {U V : Matrix (Fin d) (Fin d) ℂ}
    (hu : Uᴴ * U = 1) {η : ℝ} (herr : ‖V - U‖ ≤ η) :
    ‖Vᴴ * V - 1‖ ≤ (1 + η) * η + η := by
  have hu' := unitary_norm hu
  have hv : ‖V‖ ≤ 1 + η := by
    calc
      ‖V‖ = ‖U + (V - U)‖ := by rw [show U + (V - U) = V by abel]
      _ ≤ ‖U‖ + ‖V - U‖ := norm_add_le _ _
      _ ≤ 1 + η := add_le_add hu' herr
  have he : Vᴴ * V - 1 = Vᴴ * (V - U) + (V - U)ᴴ * U := by
    rw [Matrix.conjTranspose_sub, mul_sub, sub_mul, hu]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul hv herr (norm_nonneg _) ((norm_nonneg _).trans hv)
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_mul herr hu' (norm_nonneg _) ((norm_nonneg _).trans herr)).trans (mul_one _).le

end FrontierWitness
end
