import KTheta6N.Spine.RateZeroClass

/-! The actual finite local comparison, using the independently attempted
zero-class lemmas. The exact continuum cell semantics and global rate remain
separate. External Windows Lean and theorem-level audit are required. -/

open Finset Filter Topology MeasureTheory
open scoped BigOperators
namespace KTheta.RateFirst
noncomputable section

/-- The full finite class sum consists of the exceptional zero class plus
an ordinary mesh whose exact sampling error is uniformly bounded. -/
theorem actual_deficit_mesh_error (n p : ℕ) (hp : 0 < p)
    (hodd : p % 2 = 1) (hband : n < 108*p) :
    |((∑ c ∈ Finset.range (p/2+1), Normalization.Profile.middleDeficit n p c : ℤ) : ℝ) -
      (p : ℝ) * NextProof.Rate.deficitIntegral ((n : ℝ)/(p : ℝ))| ≤ 26000000 := by
  classical
  have hhalf : 2*(p/2) < p := by omega
  have hord := RateDiscreteClose.ordinary_classes_deficit_sum n p hp hhalf
  let f : ℕ → ℝ := fun c =>
    (NextProof.Rate.ordinaryDeficit ((n : ℝ)/(p : ℝ)) ((c : ℝ)/(p : ℝ)) : ℝ)
  have hshift : (∑ c ∈ Finset.Ico 1 (p/2+1), f c) =
      ∑ j ∈ Finset.range (p/2), f (j+1) := by
    rw [Finset.sum_Ico_eq_sum_range, show p/2+1-1 = p/2 by omega]
    all_goals simp only [Nat.add_comm 1]
  have hrange : Finset.range (p/2+1) = insert 0 (Finset.Ico 1 (p/2+1)) := by
    ext c
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hfull : ((∑ c ∈ Finset.range (p/2+1),
      Normalization.Profile.middleDeficit n p c : ℤ) : ℝ) =
      (Normalization.Profile.middleDeficit n p 0 : ℝ) +
        ∑ j ∈ Finset.range (p/2), f (j+1) := by
    rw [hrange, Finset.sum_insert (by simp), hord]
    simp only [Int.cast_add, Int.cast_sum]
    rw [hshift]
    all_goals rfl
  have hmesh := RateMeshClose.ordinary_prime_scale_mesh_uniform n p hp hodd hband
  change |(p:ℝ)*NextProof.Rate.deficitIntegral ((n:ℝ)/(p:ℝ)) -
    ∑ j ∈ Finset.range (p/2), f (j+1)| ≤ 22000000 at hmesh
  have hzero : 0 ≤ (Normalization.Profile.middleDeficit n p 0 : ℝ) ∧
      (Normalization.Profile.middleDeficit n p 0 : ℝ) ≤ 4000000 := by
    constructor
    · exact_mod_cast zero_deficit_nonneg n p
    · exact_mod_cast zero_deficit_le n p hp hband
  rw [hfull]
  have hm := abs_le.mp hmesh
  apply abs_le.mpr
  constructor <;> linarith [hm.1, hm.2, hzero.1, hzero.2]


/-- Every natural quotient in the model agrees with the exact real floor. -/
theorem floor_quotient_nat (m p : ℕ) :
    ((⌊((m : ℝ)/(p : ℝ))⌋ : ℤ) : ℝ) = ((m/p : ℕ) : ℝ) := by
  rw [Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv] <;> norm_cast

/-- Uniform local approximation on the full eventual middle band. This is an
absolute error bound for the actual frozen exponent, not just its model. -/
theorem actual_local_comparison (n p : ℕ)
    (hn : Normalization.Profile.localThreshold ≤ n) (hp : p.Prime)
    (hband : n < 108*p) (hmid : p ≤ 3*n) :
    |(Normalization.Profile.L n p : ℝ) - Advance.Rate.sampledProfile n p| ≤ 26002590 := by
  have hn0 : 0 < n := by
    unfold Normalization.Profile.localThreshold at hn
    omega
  have hp0 : 0 < p := hp.pos
  have hp2 := Large.Middle.middle_prime_gt_two n p hn hband
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn0)
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp0)
  have hquot := RateLocal.actual_quotient_error n p hn0 hp0 hband
  have hdef := actual_deficit_mesh_error n p hp0 hodd hband
  have hsig := Phase7.Rates.sigma_middle_quotient_sum n p hn hp hband
  have hsigR : (Normalization.Profile.sigma n p : ℝ) =
      12*(n : ℝ)*(((8*n)/p : ℕ) : ℝ) -
      60*(n : ℝ)*((n/p : ℕ) : ℝ) -
      2*(∑ j ∈ Finset.Ico 1 (6*n), (((2*j)/p : ℕ) : ℝ)) := by
    have hc := congrArg (fun z : ℤ => (z : ℝ)) hsig
    simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_sum, Int.cast_natCast, Int.cast_ofNat] at hc
    exact hc
  have hL : (Normalization.Profile.L n p : ℝ) =
      (Normalization.Profile.sigma n p : ℝ) +
      6*(n : ℝ)*(Normalization.Profile.middleLevel n p : ℝ) -
      ((∑ c ∈ Finset.range (p/2+1), Normalization.Profile.middleDeficit n p c : ℤ) : ℝ) -
      24*(n : ℝ) := by
    have hn' : ¬ n < Normalization.Profile.localThreshold := Nat.not_lt_of_ge hn
    have hs' : ¬ 108*p ≤ n := Nat.not_le_of_lt hband
    have hLz : Normalization.Profile.L n p =
        Normalization.Profile.sigma n p +
          (Int.ofNat (6*n)) * Normalization.Profile.middleLevel n p -
          (∑ c ∈ Finset.range (p/2+1), Normalization.Profile.middleDeficit n p c) -
          4 * Int.ofNat (6*n) := by
      simp only [Normalization.Profile.L, if_neg hn', if_neg hs', if_pos hmid,
        Normalization.Profile.Lmiddle]
    have hc := congrArg (fun z : ℤ => (z : ℝ)) hLz
    simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_sum, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hc
    simp only [Int.cast_sum]
    convert hc using 1 <;> ring
  have hprofile : Advance.Rate.sampledProfile n p =
      12*(n : ℝ)*(((8*n)/p : ℕ) : ℝ) -
      60*(n : ℝ)*((n/p : ℕ) : ℝ) -
      2*(n : ℝ)*NextProof.Rate.quotientIntegral ((n : ℝ)/(p : ℝ)) +
      6*(n : ℝ)*(Normalization.Profile.middleLevel n p : ℝ) -
      (p : ℝ)*NextProof.Rate.deficitIntegral ((n : ℝ)/(p : ℝ)) -
      24*(n : ℝ) := by
    have h8 : ((⌊8*((n : ℝ)/(p : ℝ))⌋ : ℤ) : ℝ) =
        (((8*n)/p : ℕ) : ℝ) := by
      have hreal : 8*((n : ℝ)/(p : ℝ)) = (((8*n : ℕ) : ℝ)/(p : ℝ)) := by
        push_cast
        ring
      rw [hreal, floor_quotient_nat]
    have h1 := floor_quotient_nat n p
    have hlevel := RateDiscreteClose.middle_level_eq_model n p
    unfold Advance.Rate.sampledProfile NextProof.Rate.profile
    rw [h8, h1, ← hlevel]
    field_simp [hnR, hpR] <;> ring
  rw [hL, hsigR, hprofile]
  have hd := abs_le.mp hdef
  apply abs_le.mpr
  constructor <;> linarith [hquot.1, hquot.2, hd.1, hd.2]

/-- Consequently the actual frozen normalizer has the audited finite profile
comparison, with no remaining local-comparison hypothesis. -/
theorem sampled_profile_comparison :
    P3MidRate.ProfileComparison Advance.Rate.sampledProfile 26002590 := by
  apply Advance.Rate.profileComparison_of_absolute_error
  filter_upwards [eventually_ge_atTop Normalization.Profile.localThreshold] with n hn
  intro p hp hs hm
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  exact actual_local_comparison n p hn hp' (Nat.lt_of_not_ge hs) hm

end
end KTheta.RateFirst
