import KTheta6N.Spine.RateQuotientFirst

/-!
# Quotient integral across arbitrary floor bands

This candidate proves the actual quotient integral for every positive x,
using the previously checked one-band integral and induction over bands.  It
does not provide the deficit cell geometry or connect any certificate piece
to the profile.  It requires external Lean compilation and axiom audit.
-/

open MeasureTheory Set intervalIntegral
namespace KTheta.ThirdRateQuotient
noncomputable section

/-- Integrability of the actual rescaled floor on any finite interval. -/
theorem floor_interval_integrable (d a b : ℝ) (hd : 0 ≤ d) :
    IntervalIntegrable (fun t : ℝ => ((⌊d*t⌋ : ℤ) : ℝ)) volume a b := by
  have hm : Monotone (fun t : ℝ => ((⌊d*t⌋ : ℤ) : ℝ)) := by
    intro s t hst
    have hh : (⌊d*s⌋ : ℤ) ≤ ⌊d*t⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left hst hd)
    change ((⌊d*s⌋ : ℤ) : ℝ) ≤ ((⌊d*t⌋ : ℤ) : ℝ)
    exact_mod_cast hh
  exact hm.intervalIntegrable

/-- Integration over every complete floor band through m/d. -/
theorem complete_floor_bands (d : ℝ) (hd : 0 < d) (m : ℕ) :
    (∫ t in (0:ℝ)..((m:ℝ)/d), ((⌊d*t⌋ : ℤ) : ℝ)) =
      (m:ℝ)*((m:ℝ)-1)/(2*d) := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  induction m with
  | zero => simp
  | succ m ih =>
    have horder : (m:ℝ)/d ≤ ((m:ℝ)+1)/d := by
      apply div_le_div_of_nonneg_right _ hd.le
      linarith
    have hlo : ((m:ℤ):ℝ) ≤ d*((m:ℝ)/d) := by
      simp only [Int.cast_natCast]
      field_simp [hd0] <;> first | exact le_rfl | positivity
    have hhi : d*(((m:ℝ)+1)/d) ≤ (((m:ℤ)+1:ℤ):ℝ) := by
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
      field_simp [hd0] <;> first | exact le_rfl | positivity
    have hband := SecondRateQuotient.floor_band_integral d ((m:ℝ)/d)
      (((m:ℝ)+1)/d) (m:ℤ) hd horder hlo hhi
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (floor_interval_integrable d 0 ((m:ℝ)/d) hd.le)
      (floor_interval_integrable d ((m:ℝ)/d) (((m:ℝ)+1)/d) hd.le)
    have hresult : (∫ t in (0:ℝ)..(((m:ℝ)+1)/d), ((⌊d*t⌋ : ℤ) : ℝ)) =
        ((m:ℝ)+1)*((m:ℝ)+1-1)/(2*d) := by
      rw [ih, hband] at hadd
      simp only [Int.cast_natCast] at hadd
      calc
        (∫ t in (0:ℝ)..(((m:ℝ)+1)/d), ((⌊d*t⌋ : ℤ) : ℝ)) =
            (m:ℝ)*((m:ℝ)-1)/(2*d) + (m:ℝ)*(((m:ℝ)+1)/d-(m:ℝ)/d) := hadd.symm
        _ = ((m:ℝ)+1)*((m:ℝ)+1-1)/(2*d) := by
          field_simp [hd0] <;> ring
    simpa only [Nat.cast_succ] using hresult

/-- The floor integral at any endpoint lying in the m-th band. -/
theorem floor_integral_at_band (d t : ℝ) (m : ℕ) (hd : 0 < d)
    (hlo : (m:ℝ) ≤ d*t) (hhi : d*t ≤ (m:ℝ)+1) :
    (∫ u in (0:ℝ)..t, ((⌊d*u⌋ : ℤ) : ℝ)) =
      (m:ℝ)*t - (m:ℝ)*((m:ℝ)+1)/(2*d) := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hat : (m:ℝ)/d ≤ t := (div_le_iff₀ hd).2 (by nlinarith [hlo])
  have ha : ((m:ℤ):ℝ) ≤ d*((m:ℝ)/d) := by
    simp only [Int.cast_natCast]
    field_simp [hd0] <;> first | exact le_rfl | positivity
  have hb : d*t ≤ (((m:ℤ)+1:ℤ):ℝ) := by
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hhi
  have hband := SecondRateQuotient.floor_band_integral d ((m:ℝ)/d) t (m:ℤ)
    hd hat ha hb
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (floor_interval_integrable d 0 ((m:ℝ)/d) hd.le)
    (floor_interval_integrable d ((m:ℝ)/d) t hd.le)
  rw [complete_floor_bands d hd m, hband] at hadd
  simp only [Int.cast_natCast] at hadd
  calc
    (∫ u in (0:ℝ)..t, ((⌊d*u⌋ : ℤ) : ℝ)) =
        (m:ℝ)*((m:ℝ)-1)/(2*d) + (m:ℝ)*(t-(m:ℝ)/d) := hadd.symm
    _ = (m:ℝ)*t - (m:ℝ)*((m:ℝ)+1)/(2*d) := by
      field_simp [hd0] <;> ring

/-- Exact quotient integral for all positive x, including floor boundaries. -/
theorem quotient_integral_formula (x : ℝ) (hx : 0 < x) :
    NextProof.Rate.quotientIntegral x =
      6*(⌊12*x⌋₊ : ℝ) - (⌊12*x⌋₊ : ℝ)*((⌊12*x⌋₊ : ℝ)+1)/(4*x) := by
  let m : ℕ := ⌊12*x⌋₊
  have hd : 0 < 2*x := by positivity
  have hlo : (m:ℝ) ≤ (2*x)*6 := by
    dsimp [m]
    have h := Nat.floor_le (show (0:ℝ) ≤ 12*x by positivity)
    linarith
  have hhi : (2*x)*6 ≤ (m:ℝ)+1 := by
    dsimp [m]
    have h := Nat.lt_floor_add_one (12*x)
    linarith
  have h := floor_integral_at_band (2*x) 6 m hd hlo hhi
  unfold NextProof.Rate.quotientIntegral
  change (∫ t in (0:ℝ)..(6:ℝ), ((⌊(2*x)*t⌋ : ℤ) : ℝ)) = _
  rw [h]
  dsimp [m]
  field_simp [ne_of_gt hx] <;> ring

end
end KTheta.ThirdRateQuotient
