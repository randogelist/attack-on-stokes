import KTheta6N.Spine.N3RateCell

/-!
Endpoint-safe integration for the frozen middle-rate profile.  The equalities
below permit profile jumps at cell endpoints.  They do not establish a profile
shape, cover the profile with cells, connect the supplied rational certificate
to the profile, or prove the weighted-prime limit.

This candidate has not been checked by the native Windows compiler or axiom
audit.
-/

open Filter Topology MeasureTheory Set intervalIntegral
namespace KTheta.NextStage.RateAE
noncomputable section

/-- Exact integral of the model used on one profile cell. -/
theorem model_integral {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, (A * x ^ (-2 : ℤ) + B * x ^ (-3 : ℤ))) =
      A * (1/a - 1/b) + (B/2) * (1/a^2 - 1/b^2) := by
  have hx : ∀ x ∈ Set.uIcc a b, 0 < x := by
    intro x hx
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hx
      exact ha.trans_le hx.1
    · rw [uIcc_of_ge hab] at hx
      exact hb.trans_le hx.1
  have h2 : IntervalIntegrable (fun x : ℝ => x ^ (-2 : ℤ)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.zpow₀ (-2) (fun x hx' => Or.inl (hx x hx').ne')
  have h3 : IntervalIntegrable (fun x : ℝ => x ^ (-3 : ℤ)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.zpow₀ (-3) (fun x hx' => Or.inl (hx x hx').ne')
  rw [intervalIntegral.integral_add (h2.const_mul A) (h3.const_mul B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    NextThree.Rate.integral_inv_square ha hb, NextThree.Rate.integral_inv_cube ha hb]
  ring

/-- Open-cell profile shape suffices; neither endpoint is constrained. -/
theorem profile_cell_integral_Ioo {a b A B : ℝ} (ha : 0 < a) (hab : a < b)
    (hshape : ∀ x ∈ Set.Ioo a b, NextProof.Rate.profile x = A + B/x) :
    (∫ x in a..b, NextProof.Rate.profile x / x^2) =
      A * (1/a - 1/b) + (B/2) * (1/a^2 - 1/b^2) := by
  have hb : 0 < b := ha.trans hab
  calc
    (∫ x in a..b, NextProof.Rate.profile x / x^2) =
        ∫ x in a..b, (A * x ^ (-2 : ℤ) + B * x ^ (-3 : ℤ)) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hab.le
          intro x hx
          have hx0 : x ≠ 0 := (ha.trans hx.1).ne'
          change NextProof.Rate.profile x / x^2 = A * x ^ (-2 : ℤ) + B * x ^ (-3 : ℤ)
          rw [hshape x hx]
          simp only [zpow_neg, zpow_ofNat]
          field_simp [hx0] <;> ring
    _ = _ := model_integral ha hb

/-- Almost-everywhere shape suffices for either endpoint orientation. -/
theorem profile_cell_integral_ae {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hshape : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc a b →
      NextProof.Rate.profile x = A + B/x) :
    (∫ x in a..b, NextProof.Rate.profile x / x^2) =
      A * (1/a - 1/b) + (B/2) * (1/a^2 - 1/b^2) := by
  have hx : ∀ x ∈ Set.uIcc a b, 0 < x := by
    intro x hx
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hx
      exact ha.trans_le hx.1
    · rw [uIcc_of_ge hab] at hx
      exact hb.trans_le hx.1
  calc
    (∫ x in a..b, NextProof.Rate.profile x / x^2) =
        ∫ x in a..b, (A * x ^ (-2 : ℤ) + B * x ^ (-3 : ℤ)) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [hshape] with x hxshape
          intro hmem
          have hx0 : x ≠ 0 := (hx x (Set.uIoc_subset_uIcc hmem)).ne'
          change NextProof.Rate.profile x / x^2 = A * x ^ (-2 : ℤ) + B * x ^ (-3 : ℤ)
          rw [hxshape hmem]
          simp only [zpow_neg, zpow_ofNat]
          field_simp [hx0] <;> ring
    _ = _ := model_integral ha hb

end
end KTheta.NextStage.RateAE
