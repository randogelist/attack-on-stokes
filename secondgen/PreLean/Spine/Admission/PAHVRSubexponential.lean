import PreLean.Spine.Admission.PAHVRAsymptotic
import PreLean.Spine.Admission.PAHVRPowerMoments
import PreLean.Spine.Admission.PAHVRGrowth
import PreLean.Spine.Admission.PAHVRLogRate

/-!
# Subexponential growth of the normalized AHVR response

If d is the completed coordinate count, multiply the magnitude of the
full response at 2r by (2^d + 1)^(2r). Every nonzero gradient has a
surviving prime power at most 2^d. This strict gap forces exponential
growth after normalization, even along arbitrarily sparse subsequences.
-/
noncomputable section

namespace Secondgen.Admission
open Filter
open scoped Topology

def ahvrScaleIndex (I : Finset Index) : ℕ := 2 ^ (jetClosure I).card

def ahvrNormalizedResponse (I : Finset Index) (p : Poly) (r : ℕ) : ℝ :=
  ‖ahvrResponseSeq I p r‖ / point (ahvrScaleIndex I) ^ r

theorem ahvrNormalizedResponse_eq (I : Finset Index) (p : Poly) (r : ℕ) :
    ahvrNormalizedResponse I p r =
      ((2 : ℝ) ^ (jetClosure I).card + 1) ^ (2 * r) * ‖ahvrResponseSeq I p r‖ := by
  rw [ahvrNormalizedResponse, point, ahvrScaleIndex, Nat.cast_pow, Nat.cast_ofNat,
    one_div, inv_pow, div_inv_eq_mul, ← pow_mul, mul_comm]

theorem ahvrNormalizedResponse_nonneg (I : Finset Index) (p : Poly) (r : ℕ) :
    0 ≤ ahvrNormalizedResponse I p r :=
  div_nonneg (norm_nonneg _) (pow_nonneg (point_mem _).1 r)

private theorem ahvr_point_pos (n : ℕ) : 0 < point n := by unfold point; positivity

/-- The nonzero leading coefficient determines the exact geometric rate. -/
theorem ahvr_growth_asymptotic (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ k : ℕ, IsPrimePow (k + 1) ∧ k < ahvrScaleIndex I ∧
      mangoldtBeta I p k ≠ 0 ∧ 1 < point k / point (ahvrScaleIndex I) ∧
      Tendsto (fun r : ℕ => ahvrNormalizedResponse I p r /
        (point k / point (ahvrScaleIndex I)) ^ r) atTop (𝓝 ‖mangoldtBeta I p k‖) := by
  obtain ⟨k, hp, hmin, hk, ht⟩ := exists_ahvr_leading_prime_power I p hg
  obtain ⟨j, hj, hj'⟩ := exists_ahvr_dyadic_atom I p hg
  have hlt : k < ahvrScaleIndex I := by
    by_contra! hle
    exact hj' (hmin _ (hj.trans_le hle))
  have ha := (one_lt_div (ahvr_point_pos (ahvrScaleIndex I))).mpr (point_strictAnti hlt)
  refine ⟨k, hp, hlt, hk, ha, ht.norm.congr' ?_⟩
  filter_upwards with r
  rw [norm_div, norm_pow, Complex.norm_of_nonneg (ahvr_point_pos k).le,
    ahvrNormalizedResponse, div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero r (ahvr_point_pos (ahvrScaleIndex I)).ne')]

/-- Every nonzero gradient has a strictly positive logarithmic growth rate. -/
theorem ahvr_positive_log_rate (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ k : ℕ, IsPrimePow (k + 1) ∧ k < ahvrScaleIndex I ∧
      0 < Real.log (point k / point (ahvrScaleIndex I)) ∧
      Tendsto (fun r : ℕ => Real.log (1 + ahvrNormalizedResponse I p r) / (r : ℝ))
        atTop (𝓝 (Real.log (point k / point (ahvrScaleIndex I)))) := by
  obtain ⟨k, hp, hlt, hk, ha, ht⟩ := ahvr_growth_asymptotic I p hg
  exact ⟨k, hp, hlt, Real.log_pos ha, log_rate_of_scaled_limit ha (norm_pos_iff.mpr hk) ht⟩

/-- A fixed positive exponent eventually separates a nonzero gradient. -/
theorem ahvr_eventually_exponential (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ r : ℕ in atTop,
      Real.exp (ε * (r : ℝ)) < ahvrNormalizedResponse I p r := by
  obtain ⟨k, _, _, hk, ha, ht⟩ := ahvr_growth_asymptotic I p hg
  let a := point k / point (ahvrScaleIndex I)
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  have hratio := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (zero_lt_one.trans hb).le ha0.le) ((div_lt_one ha0).mpr hba)
  refine ⟨Real.log b, Real.log_pos hb, ?_⟩
  filter_upwards [hratio.eventually_lt ht (norm_pos_iff.mpr hk)] with r hr
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hb)]
  rw [div_pow] at hr
  exact (div_lt_div_iff_of_pos_right (pow_pos ha0 r)).mp hr

/-- Even if the unbounded subsequence depends on ε, the criterion forces
all gradient entries to vanish. -/
theorem ahvr_sparse_subexponential_iff (I : Finset Index) (p : Poly) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ r : ℕ in atTop,
      ahvrNormalizedResponse I p r ≤ Real.exp (ε * (r : ℝ))) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  constructor
  · intro h i hi
    by_contra hne
    obtain ⟨ε, hε, ht⟩ := ahvr_eventually_exponential I p ⟨i, hi, hne⟩
    exact h ε hε (ht.mono fun _ hr => not_le.mpr hr)
  · intro hg ε _
    exact ((ahvr_frequently_zero_iff I p).mpr hg).mono fun r hr => by
      rw [ahvrNormalizedResponse, hr, norm_zero, zero_div]
      exact (Real.exp_pos _).le

theorem ahvr_subexponential_iff (I : Finset Index) (p : Poly) :
    HasSubexponentialGrowth (ahvrNormalizedResponse I p) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  constructor
  · exact fun h => (ahvr_sparse_subexponential_iff I p).mp
      (fun ε hε => (h ε hε).frequently)
  · intro hg ε _
    filter_upwards with r
    have hz : ahvrResponseSeq I p r = 0 := by
      rw [ahvrResponseSeq_eq, PFunctional]
      exact Finset.sum_eq_zero fun i hi => by rw [hg i hi, zero_mul]
    rw [ahvrNormalizedResponse, hz, norm_zero, zero_div]
    exact (Real.exp_pos _).le

end Secondgen.Admission
