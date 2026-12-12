import KTheta6N.Spine.MiddleEnvelope
import KTheta6N.Spine.MiddleEndpoints

/-!
# Local lower bounds for the middle prime sum

A window carries a lower bound for the actual sampled prime sum. The bounds
compose along shared rational endpoints. No global partition is needed.
-/

open Filter KTheta

namespace KTheta6N.MiddleCell

/-- The window [l,r) in the ratio n/p corresponds to (n/r,n/l] for p. -/
def Window (l r cost : ℚ) : Prop :=
  0 < l ∧ l ≤ r ∧ KTheta.RateLower
    (fun n => KTheta.RatePrimeClose.profileCellSum n (l : ℝ) (r : ℝ)) (cost : ℝ)

/-- The single-cell PNT and the endpoint tests certify a rational lower bound. -/
theorem window_single {s : Data} {l r A B cost : ℚ} (hl : 0 < l) (hlr : l < r)
    (hv : s.Valid (l : ℝ) (r : ℝ) (A : ℝ) (B : ℝ))
    (hcost : cost ≤ A * (1/l - 1/r) + B * ((1/l^2 - 1/r^2)/2)) :
    Window l r cost := by
  refine ⟨hl, hlr.le, ?_⟩
  have hl' : 0 < (l : ℝ) := Rat.cast_pos.mpr hl
  have hlr' : (l : ℝ) < (r : ℝ) := Rat.cast_lt.mpr hlr
  have hcost' := (Rat.cast_le (K := ℝ)).mpr hcost
  push_cast at hcost'
  have hlim := RatePrimeClose.affineCellSum_tendsto l r A B hl' hlr'
  have hrate := KTheta.Middle.rateLower_of_normalized_limit
    (fun n => RatePrimeClose.affineCellSum n l r A B) _ _ hlim hcost'
  intro ε hε
  filter_upwards [hrate ε hε, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  exact hn.trans (MoRateAmend.profileCellSum_ge_affine n (by omega)
    l r A B hl' hlr' (s.below hl' hv))

/-- The prime window with equal endpoints is empty at each index. -/
theorem window_refl {x : ℚ} (h : 0 < x) : Window x x 0 := by
  refine ⟨h, le_rfl, ?_⟩
  intro ε hε
  apply Eventually.of_forall
  intro n
  simp only [Rat.cast_zero, zero_sub, RatePrimeClose.profileCellSum,
    Finset.Ioc_self, Finset.sum_empty]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (sq_nonneg _)

/-- Adjacent windows split exactly at the floor of n/m, even when two
of the three floors agree. -/
theorem window_add {l m r a b : ℚ} (ha : Window l m a) (hb : Window m r b) :
    Window l r (a + b) := by
  refine ⟨ha.1, ha.2.1.trans hb.2.1, ?_⟩
  intro ε hε
  filter_upwards [ha.2.2 (ε/2) (half_pos hε), hb.2.2 (ε/2) (half_pos hε)]
    with n hn hm
  have hlo : ⌊(n : ℝ)/(r : ℝ)⌋₊ ≤ ⌊(n : ℝ)/(m : ℝ)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg n)
      (Rat.cast_pos.mpr hb.1) (Rat.cast_le.mpr hb.2.1))
  have hhi : ⌊(n : ℝ)/(m : ℝ)⌋₊ ≤ ⌊(n : ℝ)/(l : ℝ)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg n)
      (Rat.cast_pos.mpr ha.1) (Rat.cast_le.mpr ha.2.1))
  have hs := Finset.sum_Ioc_consecutive
    (fun p : ℕ => Advance.Rate.sampledProfile n p * Stage2High.cPrime p) hlo hhi
  have he : RatePrimeClose.profileCellSum n l r =
      RatePrimeClose.profileCellSum n l m + RatePrimeClose.profileCellSum n m r := by
    rw [add_comm]
    exact hs.symm
  rw [he, Rat.cast_add]
  calc
    _ = ((a : ℝ) - ε/2) * (n : ℝ)^2 + ((b : ℝ) - ε/2) * (n : ℝ)^2 := by ring
    _ ≤ _ := add_le_add hn hm

/-- Transfer the complete window and its rational margin to the original
middle-prime contribution, including the sampled-profile error estimate. -/
theorem middle_of_window {c : ℚ} (h : Window (1/3) 108 c)
    (hc : -(1727/1000 : ℚ) ≤ c) :
    KTheta.RateLower KTheta.CustomPrimeSum.middle (-(1727/1000 : ℝ)) := by
  apply middleRate_of_weightedProfile
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hc'
  have hw : RateLower (fun n => RatePrimeClose.profileCellSum n (1/3) 108) (c : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h.2.2
  intro ε hε
  filter_upwards [hw ε hε] with n hn
  rw [MoRateAmend.weightedProfile_eq_window]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hc' ε) (sq_nonneg (n : ℝ))).trans hn

end KTheta6N.MiddleCell
