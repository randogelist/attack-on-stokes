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
set_option maxHeartbeats 16000000 in
lemma Data.gp_short_index_at {q : ℚ}
    (v : ∀ (l : ℕ) [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^
      (⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ : ℤ)) :
    ∀ (t : Finset D.G) n (y : Fin n → _),
      (∀ i, y i ∈ Set.image2 (((q : ℂ) • D.projectedPoincare) ·) t D.integralRamified) →
        D.GPIndexLe y (#t) (#t * finrank ℂ D.Column * D.budget) := by
  intro t n y hy
  refine ⟨D.gp_index_sum_le (#t), ?_⟩
  intro l hl ι ϑ c
  -- Use the concrete restricted-scalar maps, as in Data.short_forms.
  -- This avoids inferring generic additive/module instances through the
  -- SubmoduleElem coercion when invoking gp_index_matrix.
  obtain ⟨r, hr, N, hN, hp⟩ :=
    D.gp_lattice_at (q := q) (l := l) (ι := ι) ϑ c (v l)
  obtain ⟨u, hu, hU⟩ := IndexDvd.sup
    (N' := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing))
    (f := ((q : ℂ) • D.projectedPoincare · |>.restrictScalars embValRing))
    (fun s ↦ hN.comap (D.ramifiedColumns.subtype.restrictScalars _) le_rfl
      (fun φ _ hφ ↦ hp s φ hφ)) t _ y
    (fun k ↦ subset_span (.inl (Set.image2_subset_left
      (by exact fun _ ↦ (· l)) (hy k))))
  rw [← pow_mul] at hu
  have hrt : r * #t ≤ D.gpIndexPower (#t) l := by
    unfold Data.gpIndexPower
    exact (Nat.mul_le_mul_right (#t) hr).trans_eq (Nat.mul_comm _ _)
  have hd : u.det ∣ (l : embValRing) ^ D.gpIndexPower (#t) l :=
    hu.trans ⟨(l : embValRing) ^ (D.gpIndexPower (#t) l - r * #t),
      by rw [← pow_add, Nat.add_sub_of_le hrt]⟩
  exact ⟨u, gp_index_norm_of_dvd (l := l) (ι := ι)
    (D.gpIndexPower (#t) l) u.det hd, hU⟩
end
