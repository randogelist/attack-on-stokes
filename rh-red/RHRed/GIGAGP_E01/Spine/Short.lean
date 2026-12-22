import RHRed.GIGAGP_E01.Spine.Shared

/-!
GIGA_GP E01 · Short
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

-- New/Endgame/ShortAndEnough.lean L130–168. Record the index function.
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

set_option maxHeartbeats 12000000 in
/-- All integral translate bounds at the given rational multiplier. -/
lemma Data.gp_short_index_at {q : ℚ}
    (v : ∀ (l : ℕ) [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^
      (⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ : ℤ)) :
    ∀ (t : Finset D.G) n (y : Fin n → _),
      (∀ i, y i ∈ Set.image2 (((q : ℂ) • D.projectedPoincare) ·) t D.integralRamified) →
        D.GPIndexLe y (#t) (#t * finrank ℂ D.Column * D.budget) := by
  choose Ψ G S using D.seesaw.choose_spec
  refine fun t n y h ↦
    ⟨fun U ↦ by
      refine (sum_le_sum (fun p _ ↦ D.gpIndex_le _ p)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (D.sum_allowedLoss_mul_log_le U) (by positivity), fun l _ ι ϑ c ↦
    (exists_indexDvd_Bmu_divisible (Int.ceil_lt_add_one _)).elim fun n a ↦ a.2.elim fun _ b ↦
    (IndexDvd.sup (N' := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)) (f :=
    ((q : ℂ) • D.projectedPoincare · |>.restrictScalars embValRing)) (fun s ↦ b.1.comap
    (D.ramifiedColumns.subtype.restrictScalars _) le_rfl fun φ _ h ↦ congr($((D.Θ ϑ).map_smul ..) ∈
    integralForms ι).mpr (goodProjTranslate_mem_integralForms ι (fun g ↦ by
    erw [weylGauge_smul, congr($(S ..).1 g)]
    simpa [v, weylGauge_smul, ← Int.floor_neg] using (b.2 _ _ (G ϑ) c _ h φ.2).2 g) s)) t _ y
    fun k ↦ subset_span (.inl (Set.image2_subset_left (by exact fun _ ↦ (· l)) (h k)))).imp
    fun u ⟨k, h⟩ ↦ ⟨?_, h⟩⟩
  · apply (Valuation.valuationSubring.integers _).le_of_dvd at k
    simp [norm_p_eq_inv, ← NNReal.coe_le_coe] at k
    grw [← k, ← le_log_iff_exp_le] <;> simp [NeZero.pos]
    have hfl : (n : ℝ) ≤ (⌊D.allowedLoss l * finrank ℂ D.Column⌋₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.le_floor a.1)
    simp only [gpIndex, gpIndexPower, Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hfl (mul_nonneg (#t).cast_nonneg (log_natCast_nonneg l))]
end
