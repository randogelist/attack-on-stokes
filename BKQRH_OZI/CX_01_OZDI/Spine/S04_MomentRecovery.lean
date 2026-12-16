import CX_01_OZDI.Spine.S03_LocalFunctional
namespace CX01OZDI
-- Complex boundary recovery: isolate the N-th term at N^2 + i*y.
-- Off-diagonal norm <= y*(N+1)*sum |b|.
def RecoveryBridge : Prop :=
  SummabilityBridge → FunctionalRigidity →
  ∀ p : Poly, Relation p → ∀ n, coefficient p n = 0
end CX01OZDI

namespace CX01OZDI
-- Scalar end of quantitative recovery. The analytic estimate is a separate
-- obligation: N^2 * |b N| <= y^2 * mass for every positive y.
theorem scalar_recovery (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : ∀ y : ℝ, 0 < y → a ≤ y^2 * M) : a = 0 := by
  by_contra hn
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hn)
  let y : ℝ := min 1 (a / (2 * (M + 1)))
  have hd : 0 < 2 * (M + 1) := by linarith
  have hy : 0 < y := lt_min (by norm_num) (div_pos hap hd)
  have hy1 : y ≤ 1 := min_le_left _ _
  have hy2 : y ≤ a / (2 * (M + 1)) := min_le_right _ _
  have hy3 := (le_div_iff₀ hd).mp hy2
  have hsq : y^2 ≤ y := by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hy1)]
  have hmul := mul_le_mul_of_nonneg_right hsq hM
  have hh := h y hy
  nlinarith
end CX01OZDI

namespace CX01OZDI
-- Scalar endpoint for the complex boundary estimate.
theorem linear_recovery (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : ∀ y : ℝ, 0 < y → a ≤ y * M) : a = 0 := by
  by_contra hn
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hn)
  have hd : 0 < M + 1 := by linarith
  have hy : 0 < a / (M + 1) := div_pos hap hd
  have hh := h (a / (M + 1)) hy
  have he : a / (M + 1) * (M + 1) = a := div_mul_cancel₀ _ (ne_of_gt hd)
  nlinarith
end CX01OZDI

namespace CX01OZDI
-- Scalar recovery on the restricted interval (0,1].
theorem restricted_linear_recovery (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : ∀ y : ℝ, 0 < y → y ≤ 1 → a ≤ y * M) : a = 0 := by
  by_contra hn
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hn)
  have hd : 0 < M + 1 := by linarith
  let y : ℝ := min 1 (a / (M + 1))
  have hy : 0 < y := lt_min (by norm_num) (div_pos hap hd)
  have hy1 : y ≤ 1 := min_le_left _ _
  have hy2 : y ≤ a / (M + 1) := min_le_right _ _
  have hmul := (le_div_iff₀ hd).mp hy2
  have hh := h y hy hy1
  nlinarith

-- Explicit analytic obligation, not a proved theorem.
def BoundaryEstimateBridge : Prop :=
  SummabilityBridge → ∀ (p : Poly) (n : ℕ) (y : ℝ), 0 < y →
    ‖(y : ℂ) * PFunctional p ((((n : ℂ) + 1)^2) + (y : ℂ) * Complex.I) -
      Complex.I * (((n : ℂ) + 1)^2) * coefficient p n‖ ≤
      y * ((n : ℝ) + 2) * (∑' j : ℕ, ‖coefficient p j‖)
end CX01OZDI

namespace CX01OZDI
-- R7: discharge scalar recovery from the explicit quantitative estimate.
theorem coefficient_zero_of_bounded (he : BoundaryEstimateBridge)
    (hs : SummabilityBridge) (hb : BoundaryBounded)
    (p : Poly) (hp : Relation p) (n : ℕ) : coefficient p n = 0 := by
  obtain ⟨C, hC, hbound⟩ := hb p hp n
  let A : ℂ := Complex.I * (((n : ℂ) + 1)^2) * coefficient p n
  let M : ℝ := ((n : ℝ) + 2) * (∑' j : ℕ, ‖coefficient p j‖)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (tsum_nonneg fun _ => norm_nonneg _)
  have hzero : ‖A‖ = 0 := by
    apply restricted_linear_recovery ‖A‖ (C + M) (norm_nonneg _) (add_nonneg hC hM)
    intro y hy hy1
    let B : ℂ := (y : ℂ) * PFunctional p ((((n : ℂ) + 1)^2) + (y : ℂ) * Complex.I)
    have hB : ‖B‖ ≤ y * C := by
      dsimp [B]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
      exact mul_le_mul_of_nonneg_left (hbound y hy hy1) hy.le
    have hE : ‖B - A‖ ≤ y * M := by
      simpa [A, B, M, mul_assoc] using he hs p n y hy
    have ht := norm_add_le B (-(B - A))
    rw [norm_neg, show B + -(B - A) = A by abel] at ht
    linarith
  have hz : A = 0 := norm_eq_zero.mp hzero
  have hn : (n : ℂ) + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ hn))
end CX01OZDI
