import CX_01_OZDI.Spine.RR01_MinimalPolynomial
noncomputable section
namespace CX01OZDI
-- Energy in the recovered RR coefficients; residue normalization is on paper.
def rrEnergy (p : Poly) : ℝ := ∑' n : ℕ, ‖coefficient p n‖ ^ 2

theorem rr_minimal_coefficient (p : Poly) (hp : RRMinimal p) :
    ∃ n, coefficient p n ≠ 0 := separation_derived p (rr_minimal_gradient p hp)

-- Local boundedness suffices; no Gram expansion or analytic continuation needed.
def RRLocalBounded (p : Poly) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → y ≤ 1 →
    ‖PFunctional p ((((n : ℂ) + 1)^2) + (y : ℂ) * Complex.I)‖ ≤ C

theorem rr_local_coefficient_zero (p : Poly) (hb : RRLocalBounded p) (n : ℕ) :
    coefficient p n = 0 := by
  -- Reuse the scalar recovery argument directly, without global admission.
  obtain ⟨C, hC, hbound⟩ := hb n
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
      simpa [A, B, M, mul_assoc] using boundary_estimate_derived summability_derived p n y hy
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

theorem rr_energy_zero_of_local (p : Poly) (hb : RRLocalBounded p) : rrEnergy p = 0 := by
  simp [rrEnergy, rr_local_coefficient_zero p hb]
end CX01OZDI
