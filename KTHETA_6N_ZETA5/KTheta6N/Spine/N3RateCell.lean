import KTheta6N.Spine.ARate
import KTheta6N.Spine.LRateAggregate

/-!
Candidate bridge for the corrected middle-prime rate.  The input profile is
the actual `NextProof.Rate.profile`, including `-60 * floor x`.

This file does not assert that the listed rational numbers are the actual
cell integrals, nor that the actual prime sum tends to the profile integral.
Those semantic and asymptotic links remain explicit.  These proofs have not
been compiled or audited in the native Windows environment.
-/

open Filter Topology MeasureTheory Set intervalIntegral

namespace KTheta.NextThree.Rate
noncomputable section

/-- The exact rational total from the previously audited 4,522-piece list. -/
def pieceTotal : ℚ :=
  (Large.RateCertificate.suppliedPieces.map
    (fun t => (t.num : ℚ) / (t.den : ℚ))).sum

/-- The existing finite certificate bounds its *actual rational total*. -/
theorem certified_piece_total_lower :
    (-(1726166494686 : ℚ)) / 1000000000000 ≤ pieceTotal := by
  exact Large.RateCertificate.supplied_rational_sum_lower

theorem certified_piece_total_strict :
    (-(86421 : ℚ)) / 50000 < pieceTotal := by
  exact Large.RateCertificate.supplied_rational_sum_strict

theorem certified_piece_total_lower_real :
    (-(1726166494686 : ℝ)) / (10^12 : ℝ) ≤ (pieceTotal : ℝ) := by
  exact_mod_cast certified_piece_total_lower

/-- If the true profile integral dominates the explicit certificate total,
the previously required numerical certificate bound follows.  No equality
of the two is assumed or concluded by this theorem. -/
theorem profile_bound_of_piece_total
    (hsemantic : (pieceTotal : ℝ) ≤ NextProof.Rate.profileRate) :
    (-(1726166494686 : ℝ)) / (10^12 : ℝ) ≤ NextProof.Rate.profileRate :=
  certified_piece_total_lower_real.trans hsemantic

/-- The actual middle-prime rate, conditional only on the remaining local
comparison, model prime-sum limit, and the finite certificate's semantic
connection to the real profile. -/
theorem middle_rate_of_certified_pieces (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ᶠ n : ℕ in atTop, ∀ p ∈ CustomPrimeSum.primeSupport n,
      ¬ 108*p ≤ n → p ≤ 3*n →
      |(Normalization.Profile.L n p : ℝ) - Advance.Rate.sampledProfile n p| ≤ C)
    (hlimit : Tendsto Advance.Rate.scaledWeightedProfile atTop
      (𝓝 NextProof.Rate.profileRate))
    (hsemantic : (pieceTotal : ℝ) ≤ NextProof.Rate.profileRate) :
    RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)) :=
  Advance.Rate.middle_rate_of_sampled_profile C hC hlocal hlimit
    (profile_bound_of_piece_total hsemantic)

/-- The two interior samples uniquely reconstruct an affine expression in x.
This is the purely algebraic part of the verifier's interpolation step. -/
theorem affine_coefficients_from_samples (a b A B : ℚ) (hab : a < b) :
    let v := (2*a+b)/3
    let w := (a+2*b)/3
    ((A*w+B) - (A*v+B))/(w-v) = A ∧
      (A*v+B) - (((A*w+B)-(A*v+B))/(w-v))*v = B := by
  dsimp
  have hne : (a + 2*b)/3 - (2*a+b)/3 ≠ 0 := by linarith
  have hnum : (A*((a+2*b)/3)+B) - (A*((2*a+b)/3)+B) =
      A*((a+2*b)/3 - (2*a+b)/3) := by ring
  have hquot : ((A*((a+2*b)/3)+B) - (A*((2*a+b)/3)+B)) /
      ((a+2*b)/3 - (2*a+b)/3) = A := by
    apply (div_eq_iff hne).2
    exact hnum
  constructor
  · exact hquot
  · rw [hquot]
    ring

/-- On positive intervals, the inverse-square integral used by each profile
cell is exact. -/
theorem integral_inv_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, x ^ (-2 : ℤ) = 1/a - 1/b := by
  rw [integral_zpow (Or.inr ⟨by norm_num, fun h => ?_⟩)]
  · norm_num
    field_simp
    ring
  · rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at h
      linarith [h.1]
    · rw [uIcc_of_ge hab] at h
      linarith [h.1]

/-- On positive intervals, the inverse-cube integral used by each profile
cell is exact. -/
theorem integral_inv_cube {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, x ^ (-3 : ℤ) = (1/a^2 - 1/b^2)/2 := by
  rw [integral_zpow (Or.inr ⟨by norm_num, fun h => ?_⟩)]
  · norm_num
    field_simp
    ring
  · rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at h
      linarith [h.1]
    · rw [uIcc_of_ge hab] at h
      linarith [h.1]

/-- Exact analytic integration of a cell once its affine-in-1/x profile has
been established.  The shape hypothesis is deliberately local and explicit. -/
theorem profile_cell_integral {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hshape : ∀ x ∈ Set.uIcc a b,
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
  have h2 : IntervalIntegrable (fun x : ℝ => x ^ (-2 : ℤ)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.zpow₀ (-2) (fun x hx' => Or.inl (hx x hx').ne')
  have h3 : IntervalIntegrable (fun x : ℝ => x ^ (-3 : ℤ)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.zpow₀ (-3) (fun x hx' => Or.inl (hx x hx').ne')
  calc
    (∫ x in a..b, NextProof.Rate.profile x / x^2) =
        ∫ x in a..b, (A * x ^ (-2 : ℤ) + B * x ^ (-3 : ℤ)) := by
          apply intervalIntegral.integral_congr
          intro x hx'
          have hx0 : x ≠ 0 := (hx x hx').ne'
          change NextProof.Rate.profile x / x^2 = A * x ^ (-2 : ℤ) + B * x ^ (-3 : ℤ)
          rw [hshape x hx']
          simp only [zpow_neg, zpow_ofNat]
          field_simp [hx0] <;> ring
    _ = A * (∫ x in a..b, x ^ (-2 : ℤ)) +
        B * (∫ x in a..b, x ^ (-3 : ℤ)) := by
          rw [intervalIntegral.integral_add (h2.const_mul A) (h3.const_mul B),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [integral_inv_square ha hb, integral_inv_cube ha hb]
      ring

end
end KTheta.NextThree.Rate
