import RHRed.GIGAGP_E01.Spine.Shared
import RHRed.GIGAGP_E01.Spine.IndexMatrix
import RHRed.GIGAGP_E01.Spine.LocalRows

/-!
GIGA_GP E01 · Short
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
Combine the fixed prime-power bound and the local submodule at the same scalar.
-/

set_option autoImplicit true

section
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
variable {P} (D : Data P)

lemma Data.gpIndex_le (nt p : ℕ) :
    D.gpIndex nt p ≤ nt * (finrank ℂ D.Column : ℝ) * (D.allowedLoss p * log p) := by
  have hn : 0 ≤ D.allowedLoss p * (finrank ℂ D.Column : ℝ) := by
    unfold Data.allowedLoss Data.loss
    split_ifs <;> positivity
  rw [gpIndex, gpIndexPower, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.floor_le hn) (Nat.cast_nonneg nt)) (log_natCast_nonneg p)).trans_eq (by
      rw [mul_comm (D.allowedLoss p) (finrank ℂ D.Column : ℝ)]
      simp only [mul_assoc])

lemma Data.gp_index_sum_le (nt : ℕ) (U : Finset ℕ) :
    ∑ p ∈ U, D.gpIndex nt p ≤ nt * finrank ℂ D.Column * D.budget := by
  refine (sum_le_sum (fun p _ ↦ D.gpIndex_le nt p)).trans ?_
  rw [← mul_sum]
  simpa only [Nat.cast_mul] using
    (mul_le_mul_of_nonneg_left (D.sum_allowedLoss_mul_log_le U)
      (mul_nonneg (Nat.cast_nonneg nt) (Nat.cast_nonneg (finrank ℂ D.Column))))

/-- After divisibility is raised to the target exponent, the local norm
bound uses only the valuation and the norm of the prime. -/
private lemma gp_index_norm_of_dvd {l : ℕ} [hl : Fact l.Prime] [ι : PadicPlace l]
    (N : ℕ) (u : embValRing) (h : u ∣ (l : embValRing) ^ N) :
    exp (-((N : ℝ) * log l)) ≤ ‖ιₚ u‖ := by
  have hp : (0 : ℝ) < l := by exact_mod_cast hl.out.pos
  apply (Valuation.valuationSubring.integers _).le_of_dvd at h
  rw [exp_neg, exp_nat_mul, exp_log hp]
  simpa [norm_p_eq_inv, ← NNReal.coe_le_coe, inv_pow] using h

/-- All integral translate bounds at the given rational multiplier. -/
lemma Data.gp_short_index_at {q : ℚ}
    (v : ∀ (l : ℕ) [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^
      (⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ : ℤ)) :
    ∀ (t : Finset D.G) n (y : Fin n → _),
      (∀ i, y i ∈ Set.image2 (((q : ℂ) • D.projectedPoincare) ·) t D.integralRamified) →
        D.GPIndexLe y (#t) (#t * finrank ℂ D.Column * D.budget) := by
  intro t n y hy
  refine ⟨D.gp_index_sum_le (#t), ?_⟩
  intro l hl ι ϑ c
  exact GPArithmetic.gp_index_matrix
    (O := embValRing) (K := ℂ) (p := (l : embValRing)) (M := D.integralColumns)
    (bound := ⌊D.allowedLoss l * finrank ℂ D.Column⌋₊)
    D.ramifiedColumns.subtype ((q : ℂ) • D.projectedPoincare)
    (D.Θ ϑ) (integralForms ι)
    (D.gp_lattice_at (q := q) (l := l) (ι := ι) ϑ c (v l))
    (A := D.integralRamified) (fun _ hx ↦ hx l) t y hy
    (fun d ↦ exp (-D.gpIndex (#t) l) ≤ ‖ιₚ d‖)
    (gp_index_norm_of_dvd (l := l) (ι := ι) (D.gpIndexPower (#t) l))
end
