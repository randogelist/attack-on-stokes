import URHCXSpine.Spine.Products
import URHCXSpine.Spine.Sampling

/-! From the integer threshold to the signed real estimate. The prime-power
and ramified-place error is a separate, two-sided analytic input. -/

set_option autoImplicit false
noncomputable section
namespace URHCXSpine
open Filter

def logRatio (L R : ℕ → ℕ) (M : ℕ) : ℝ :=
  Real.log (L M : ℝ) - Real.log (R M : ℝ)

def SplitRemainder (D : ℝ → ℝ) (L R : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ᶠ M : ℕ in atTop,
    |sampleSum D M - logRatio L R M| ≤ A * (M : ℝ) ^ ((7 : ℝ) + δ)

theorem threshold_log_le {h M : ℕ} (hh : 0 < h) (hm : 1 ≤ M)
    {δ : ℝ} (hd : 1 / (h : ℝ) ≤ δ) :
    Real.log (threshold h M : ℝ) ≤ Real.log 2 * (M : ℝ) ^ ((7 : ℝ) + δ) := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hpow : (floorRoot h M : ℝ) ^ h ≤ (M : ℝ) := by
    exact_mod_cast floorRoot_pow_le hh M
  have hroot : (floorRoot h M : ℝ) ≤ (M : ℝ) ^ δ := by
    calc
      (floorRoot h M : ℝ) =
          (floorRoot h M : ℝ) ^ ((h : ℝ) * (1 / (h : ℝ))) := by
        rw [show (h : ℝ) * (1 / (h : ℝ)) = 1 by field_simp, Real.rpow_one]
      _ = ((floorRoot h M : ℝ) ^ h) ^ (1 / (h : ℝ)) := by
        rw [Real.rpow_mul (by positivity : 0 ≤ (floorRoot h M : ℝ)), Real.rpow_natCast]
      _ ≤ (M : ℝ) ^ (1 / (h : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
      _ ≤ (M : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le hM hd
  have hpow7 : (M : ℝ) ^ (7 : ℕ) = (M : ℝ) ^ (7 : ℝ) := by
    simpa using (Real.rpow_natCast (M : ℝ) 7).symm
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmp : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM
  calc
    Real.log (threshold h M : ℝ) =
        Real.log 2 * ((M : ℝ) ^ (7 : ℕ) * (floorRoot h M : ℝ)) := by
      unfold threshold
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_pow, mul_comm]
    _ ≤ Real.log 2 * ((M : ℝ) ^ (7 : ℕ) * (M : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot (by positivity)) hlog
    _ = _ := by rw [hpow7, Real.rpow_add hmp]

theorem signed_of_integer {D : ℝ → ℝ} {L R : ℕ → ℕ}
    (lpos : ∀ M, 0 < L M) (rpos : ∀ M, 0 < R M)
    (tail : SplitRemainder D L R) (test : IntegerTest L R) : SignedBound D := by
  intro δ hδ
  obtain ⟨A, hA, ht⟩ := tail δ hδ
  obtain ⟨h, hhδ⟩ := exists_nat_gt (1 / δ)
  have hr : (0 : ℝ) < h := lt_trans (by positivity) hhδ
  have hh : 0 < h := by exact_mod_cast hr
  have hd : 1 / (h : ℝ) ≤ δ := by
    apply (div_le_iff₀ hr).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hhδ).le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A + Real.log 2, add_pos hA hlog, ?_⟩
  filter_upwards [ht, test h hh, eventually_ge_atTop (1 : ℕ)] with M htail hcmp hm
  have hl : (0 : ℝ) < L M := by exact_mod_cast lpos M
  have hR : (0 : ℝ) < R M := by exact_mod_cast rpos M
  have hp : (0 : ℝ) < threshold h M := by exact_mod_cast threshold_pos h M
  have hcmp' : (L M : ℝ) ≤ (threshold h M : ℝ) * (R M : ℝ) := by
    exact_mod_cast hcmp
  have htlog := Real.log_le_log hl hcmp'
  rw [Real.log_mul hp.ne' hR.ne'] at htlog
  have hthreshold := threshold_log_le hh hm hd
  unfold logRatio at htail
  rw [add_mul]
  linarith only [htlog, hthreshold, (abs_le.mp htail).2]

theorem tower_signed {T : TowerData} {j : ℕ} {D : ℝ → ℝ}
    (tail : SplitRemainder D (T.left j) (T.right j))
    (test : IntegerTest (T.left j) (T.right j)) : SignedBound D :=
  signed_of_integer
    (fun M => mul_pos (degreeProduct_pos _ _ M) (degreeProduct_pos _ _ M))
    (fun M => mul_pos (degreeProduct_pos _ _ M) (degreeProduct_pos _ _ M))
    tail test

end URHCXSpine
end
