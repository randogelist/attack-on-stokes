import CollatzPrefixCount.Spine.Barrier
set_option autoImplicit false
noncomputable section

namespace ConditionalClosure.Reciprocal20

/-- Bounded subsolutions with negative mean displacement are controlled
by the lower boundary strip, without continuity or measurability. -/
theorem boundary_control (f : ℝ → ℝ) {d b c M U : ℝ}
    (hc : 0 ≤ c) (hbc : c < b)
    (hu : ∀ v, d ≤ v → f v ≤ U)
    (low : ∀ v, d ≤ v → v ≤ d + b → f v ≤ M)
    (step : ∀ v, d + b ≤ v → 2 * f v ≤ f (v - b) + f (v + c))
    (x : ℝ) (hx : d ≤ x) : f x ≤ M := by
  by_contra! hbad
  let s := (f x - M) / (1 + (x - d))
  have hs : 0 < s := div_pos (sub_pos.mpr hbad) (by linarith)
  have he : s * (1 + (x - d)) = f x - M :=
    div_mul_cancel₀ _ (by linarith : 1 + (x - d) ≠ 0)
  let F : ℝ → ℝ := fun v => f v - s * (v - d)
  let A := F '' Set.Ici d
  let S := sSup A
  have hbdd : BddAbove A := by
    refine ⟨U, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    change d ≤ v at hv
    exact (sub_le_self (f v) (mul_nonneg hs.le (sub_nonneg.mpr hv))).trans (hu v hv)
  have hsup (v : ℝ) (hv : d ≤ v) : F v ≤ S :=
    le_csSup hbdd (show F v ∈ A from ⟨v, hv, rfl⟩)
  have hxS : M < S := by
    refine lt_of_lt_of_le ?_ (hsup x hx)
    dsimp only [F]
    rw [mul_add, mul_one] at he
    linarith only [he, hs]
  let δ := s * (b - c) / 2
  have hδ : 0 < δ := div_pos (mul_pos hs (sub_pos.mpr hbc)) (by norm_num)
  have hm : S ≤ max M (S - δ) := by
    refine csSup_le (show A.Nonempty from ⟨F x, x, hx, rfl⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    change d ≤ v at hv
    rcases le_total v (d + b) with h | h
    · exact ((sub_le_self (f v) (mul_nonneg hs.le (sub_nonneg.mpr hv))).trans
        (low v hv h)).trans (le_max_left _ _)
    · have h₁ := hsup (v - b) (by linarith)
      have h₂ := hsup (v + c) (by linarith)
      refine le_trans ?_ (le_max_right M (S - δ))
      dsimp only [F, δ] at h₁ h₂ ⊢
      linear_combination (h₁ + h₂ + step v h) / 2
  exact (not_lt_of_ge hm) (max_lt hxS (sub_lt_self S hδ))

/-- Add a bounded decreasing reciprocal power to absorb the local error.
The coefficient a is kept symbolic throughout. -/
theorem global_comparison (P : ℝ → ℝ) (a : ℕ) {d b c M D : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hbc : c < b) (hD : 0 ≤ D)
    (hp : ∀ v, P v ≤ 1)
    (low : ∀ v, d ≤ v → v ≤ d + b → P v ≤ M)
    (step : ∀ v, d + b ≤ v → P v ≤ (P (v - b) + P (v + c)) / 2 +
      D * ((a : ℝ) * ((b - c) / 2) / v ^ (a + 1)))
    (x : ℝ) (hx : d ≤ x) : P x ≤ M + D * (d ^ a)⁻¹ := by
  let F := fun v : ℝ => P v + D * (v ^ a)⁻¹
  have hcorr (v : ℝ) (hv : d ≤ v) : D * (v ^ a)⁻¹ ≤ D * (d ^ a)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hd a) (pow_le_pow_left₀ hd.le hv a)) hD
  have htop : ∀ v, d ≤ v → F v ≤ 1 + D * (d ^ a)⁻¹ :=
    fun v hv => add_le_add (hp v) (hcorr v hv)
  have hbot : ∀ v, d ≤ v → v ≤ d + b → F v ≤ M + D * (d ^ a)⁻¹ :=
    fun v hv h => add_le_add (low v hv h) (hcorr v hv)
  have hstep : ∀ v, d + b ≤ v → 2 * F v ≤ F (v - b) + F (v + c) := by
    intro v hv
    have hgap := inv_power_gap a (b := b) (c := c) (v := v)
      (by linarith) (by linarith) (by linarith)
    dsimp only [F]
    have hmul := mul_le_mul_of_nonneg_left hgap hD
    linear_combination 2 * step v hv + 2 * hmul
  have hxF : P x ≤ F x :=
    le_add_of_nonneg_right (mul_nonneg hD (inv_nonneg.mpr (pow_nonneg (hd.le.trans hx) a)))
  exact hxF.trans (boundary_control F hc hbc htop hbot hstep x hx)

end ConditionalClosure.Reciprocal20
end
