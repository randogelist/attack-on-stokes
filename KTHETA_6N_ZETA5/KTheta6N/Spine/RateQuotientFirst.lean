import KTheta6N.Spine.RateFirstCell

/-!
# First-cell quotient integral

Candidate direct evaluation for the actual quotient integral on the first
profile cell. All endpoints and identities are proved in this module; no
profile or quotient-integral hypothesis is added. External Lean and axiom
audit are still required.
-/

open MeasureTheory Set intervalIntegral
namespace KTheta.SecondRateQuotient
noncomputable section

/-- Integrate one interval on which a positive multiple remains within one
integer floor band. The strict interior avoids any endpoint convention. -/
theorem floor_band_integral (d a b : ℝ) (k : ℤ)
    (hd : 0 < d) (hab : a ≤ b)
    (hlo : (k : ℝ) ≤ d*a) (hhi : d*b ≤ ((k+1 : ℤ) : ℝ)) :
    (∫ t in a..b, ((⌊d*t⌋ : ℤ) : ℝ)) = (k : ℝ)*(b-a) := by
  have heq : ∀ t ∈ Set.Ioo a b, ((⌊d*t⌋ : ℤ) : ℝ) = (k : ℝ) := by
    intro t ht
    have hfloor : (⌊d*t⌋ : ℤ) = k := by
      apply Int.floor_eq_iff.mpr
      constructor
      · have hmul := mul_nonneg (le_of_lt hd) (sub_nonneg.mpr ht.1.le)
        nlinarith
      · simp only [Int.cast_add, Int.cast_one] at hhi ⊢
        have hmul := mul_pos hd (sub_pos.mpr ht.2)
        nlinarith
    rw [hfloor]
  calc
    (∫ t in a..b, ((⌊d*t⌋ : ℤ) : ℝ)) = ∫ _t in a..b, (k : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      exact heq
    _ = (k : ℝ)*(b-a) := by simp [smul_eq_mul, mul_comm]

/-- Exact quotient-integral value on the full first cell, with the endpoint
x=1/3 included. -/
theorem quotientIntegral_first_cell {x : ℝ}
    (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8) :
    NextProof.Rate.quotientIntegral x = 24-5/x := by
  let d : ℝ := 2*x
  have hd : 0 < d := by dsimp [d]; linarith
  have hd0 : d ≠ 0 := ne_of_gt hd
  let a1 : ℝ := 1/d
  let a2 : ℝ := 2/d
  let a3 : ℝ := 3/d
  let a4 : ℝ := 4/d
  have ha1 : d*a1 = 1 := by dsimp [a1]; field_simp [hd0]
  have ha2 : d*a2 = 2 := by dsimp [a2]; field_simp [hd0]
  have ha3 : d*a3 = 3 := by dsimp [a3]; field_simp [hd0]
  have ha4 : d*a4 = 4 := by dsimp [a4]; field_simp [hd0]
  have h0 : (0:ℝ) ≤ a1 := by dsimp [a1]; positivity
  have h12 : a1 ≤ a2 := by
    dsimp [a1,a2]
    exact div_le_div_of_nonneg_right (by norm_num) hd.le
  have h23 : a2 ≤ a3 := by
    dsimp [a2,a3]
    exact div_le_div_of_nonneg_right (by norm_num) hd.le
  have h34 : a3 ≤ a4 := by
    dsimp [a3,a4]
    exact div_le_div_of_nonneg_right (by norm_num) hd.le
  have h46 : a4 ≤ 6 := by
    dsimp [a4]
    apply (div_le_iff₀ hd).2
    dsimp [d]
    linarith
  have h6 : d*6 ≤ 5 := by dsimp [d]; linarith
  let f : ℝ → ℝ := fun t => ((⌊d*t⌋ : ℤ) : ℝ)
  have hmono : Monotone f := by
    intro a b hab
    dsimp [f]
    have hh : (⌊d*a⌋ : ℤ) ≤ ⌊d*b⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left hab hd.le)
    exact_mod_cast hh
  have hi01 : IntervalIntegrable f volume 0 a1 := hmono.intervalIntegrable
  have hi12 : IntervalIntegrable f volume a1 a2 := hmono.intervalIntegrable
  have hi23 : IntervalIntegrable f volume a2 a3 := hmono.intervalIntegrable
  have hi34 : IntervalIntegrable f volume a3 a4 := hmono.intervalIntegrable
  have hi46 : IntervalIntegrable f volume a4 6 := hmono.intervalIntegrable
  have h01 : (∫ t in (0:ℝ)..a1, f t) = 0 := by
    have h := floor_band_integral d 0 a1 0 hd h0 (by norm_num) (by simpa using ha1.le)
    simpa [f] using h
  have h12' : (∫ t in a1..a2, f t) = a2-a1 := by
    have h := floor_band_integral d a1 a2 1 hd h12 (by simpa using ha1.ge) (by simpa using ha2.le)
    simpa [f] using h
  have h23' : (∫ t in a2..a3, f t) = 2*(a3-a2) := by
    have h := floor_band_integral d a2 a3 2 hd h23 (by simpa using ha2.ge) (by simpa using ha3.le)
    simpa [f] using h
  have h34' : (∫ t in a3..a4, f t) = 3*(a4-a3) := by
    have h := floor_band_integral d a3 a4 3 hd h34 (by simpa using ha3.ge) (by simpa using ha4.le)
    simpa [f] using h
  have h46' : (∫ t in a4..(6:ℝ), f t) = 4*(6-a4) := by
    have h := floor_band_integral d a4 6 4 hd h46 (by simpa using ha4.ge) (by simpa using h6)
    simpa [f] using h
  have hi02 : IntervalIntegrable f volume 0 a2 := hmono.intervalIntegrable
  have hi03 : IntervalIntegrable f volume 0 a3 := hmono.intervalIntegrable
  have hi04 : IntervalIntegrable f volume 0 a4 := hmono.intervalIntegrable
  have hs1 := intervalIntegral.integral_add_adjacent_intervals hi01 hi12
  have hs2 := intervalIntegral.integral_add_adjacent_intervals hi02 hi23
  have hs3 := intervalIntegral.integral_add_adjacent_intervals hi03 hi34
  have hs4 := intervalIntegral.integral_add_adjacent_intervals hi04 hi46
  have heval : (∫ t in (0:ℝ)..(6:ℝ), f t) = 24 - (a1+a2+a3+a4) := by
    linarith [h01,h12',h23',h34',h46',hs1,hs2,hs3,hs4]
  unfold NextProof.Rate.quotientIntegral
  change (∫ t in (0:ℝ)..(6:ℝ), f t) = 24-5/x
  rw [heval]
  dsimp [a1,a2,a3,a4,d]
  have hx0 : x ≠ 0 := by linarith
  field_simp [hx0] <;> ring

/-- Consequently the actual profile has the correct first-cell form without
any assumed quotient-integral formula. -/
theorem profile_first_cell {x : ℝ} (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8) :
    NextProof.Rate.profile x = -18 + 1/x :=
  SecondRateFirstCell.profile_eq_first_cell_of_quotient hx hx'
    (quotientIntegral_first_cell hx hx')

end
end KTheta.SecondRateQuotient
