import RieszRoute

set_option maxHeartbeats 6000000

noncomputable section

namespace PNTRateTransfer

open Filter MeasureTheory NativePrimeProbe NativePrimeBridge
open scoped Topology BigOperators

/-- A one-sided eventual bound for the actual prime shortfall in class 1 modulo M.
Both the constant and the starting point may depend on the modulus and exponent. -/
def ThetaPowerLower (M : ℕ) (β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
    t / (Nat.totient M : ℝ) - classTheta M t ≤ C * t ^ β

private lemma weight_nonneg (M n : ℕ) : 0 ≤ primeWeight M n := by
  unfold primeWeight
  split
  · exact Real.log_natCast_nonneg n
  · exact le_rfl

private lemma theta_monotone (M : ℕ) : Monotone (classTheta M) := by
  intro x y h
  unfold classTheta
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor h)) (fun n _ _ => weight_nonneg M n)

private lemma bound_from_one (M : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : ThetaPowerLower M β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t →
       t / (Nat.totient M : ℝ) - classTheta M t ≤ K * t ^ β := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 hC
  let K : ℝ := max (max 0 C) (A / (Nat.totient M : ℝ))
  have hK : 0 ≤ K := (le_max_left 0 C).trans (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro t ht
  by_cases hAt : A ≤ t
  · exact (hA t hAt).trans (mul_le_mul_of_nonneg_right
      ((le_max_right 0 C).trans (le_max_left _ _)) (Real.rpow_nonneg (zero_le_one.trans ht) _))
  · have hpos : 0 ≤ classTheta M t := Finset.sum_nonneg (fun n _ => weight_nonneg M n)
    calc
      _ ≤ t / (Nat.totient M : ℝ) := sub_le_self _ hpos
      _ ≤ A / (Nat.totient M : ℝ) :=
        div_le_div_of_nonneg_right (le_of_not_ge hAt) (Nat.cast_nonneg _)
      _ ≤ K := le_max_right _ _
      _ ≤ K * t ^ β := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow ht hβ) hK

private lemma kernel_cont {X : ℝ} (hX : 1 ≤ X) (r : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ r) (Set.uIcc 1 X) := by
  rw [Set.uIcc_of_le hX]
  intro t ht
  exact (Real.continuousAt_rpow_const t r (Or.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt

private lemma main_mass_eval (M : ℕ) {σ X : ℝ} (hσ1 : σ < 1) (hX : 1 ≤ X) :
    (∫ t in (1:ℝ)..X, t / (Nat.totient M : ℝ) * t ^ (-1 - σ)) =
      (X ^ (1 - σ) - 1) / (1 - σ) / (Nat.totient M : ℝ) := by
  calc
    _ = ∫ t in (1:ℝ)..X, t ^ (-σ) / (Nat.totient M : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hX] at ht
      have hpos : 0 < t := zero_lt_one.trans_le ht.1
      have he : t ^ (-1 - σ) * t = t ^ (-σ) := by
        rw [← Real.rpow_add_one hpos.ne', show -1 - σ + 1 = -σ by ring]
      calc
        _ = (t ^ (-1 - σ) * t) / (Nat.totient M : ℝ) := by ring
        _ = _ := by rw [he]
    _ = _ := by
      rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith : -1 < -σ))]
      rw [Real.one_rpow, show -σ + 1 = 1 - σ by ring]

/-- Integrating t^(β−1−σ) on [1,X] costs at most 1/(σ−β), uniformly in X. -/
theorem powerKernel_bound {β σ X : ℝ} (hgap : β < σ) (hX : 1 ≤ X) :
    (∫ t in (1:ℝ)..X, t ^ (β - 1 - σ)) ≤ 1 / (σ - β) := by
  have hz : (0:ℝ) ∉ Set.uIcc 1 X := by
    rw [Set.uIcc_of_le hX]
    exact fun h => (by norm_num : ¬ (1:ℝ) ≤ 0) h.1
  rw [integral_rpow (Or.inr ⟨by linarith, hz⟩), Real.one_rpow,
    show β - 1 - σ + 1 = β - σ by ring]
  apply (div_le_iff_of_neg (sub_neg.mpr hgap)).2
  have hd : 1 / (σ - β) * (β - σ) = -1 := by
    field_simp [(sub_pos.mpr hgap).ne'] <;> ring
  rw [hd]
  linarith [Real.rpow_nonneg (zero_le_one.trans hX) (β - σ)]

/-- The exact Abel identity in v2 upgrades a one-sided power shortfall in θ to the
finite-prime Riesz criterion for every strictly larger σ below one. -/
theorem finiteLower_of_thetaPower (M : ℕ) {β σ : ℝ} (hβ : 0 ≤ β) (hgap : β < σ)
    (hσ1 : σ < 1) (h : ThetaPowerLower M β) : FiniteLower M σ := by
  obtain ⟨K, hK, h⟩ := bound_from_one M hβ h
  refine ⟨K * (1 / (σ - β)), ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  have hpos : 0 < X := zero_lt_one.trans_le hX
  let w := fun t : ℝ => t ^ (-1 - σ)
  have hw : ContinuousOn w (Set.uIcc 1 X) := kernel_cont hX _
  have hm : IntervalIntegrable (fun t : ℝ => t / (Nat.totient M : ℝ) * w t) volume 1 X :=
    ((continuous_id.div_const _).continuousOn.mul hw).intervalIntegrable
  have hθ : IntervalIntegrable (fun t : ℝ => w t * classTheta M t) volume 1 X :=
    (theta_monotone M).intervalIntegrable.continuousOn_mul hw
  have hk := ((kernel_cont hX (β - 1 - σ)).intervalIntegrable (μ := volume)).const_mul K
  have hcomp : (∫ t in (1:ℝ)..X, t / (Nat.totient M : ℝ) * w t - w t * classTheta M t) ≤
      ∫ t in (1:ℝ)..X, K * t ^ (β - 1 - σ) := by
    apply intervalIntegral.integral_mono_on hX (hm.sub hθ) hk
    intro t ht
    have htpos : 0 < t := zero_lt_one.trans_le ht.1
    have hr : t ^ β * w t = t ^ (β - 1 - σ) := by
      dsimp only [w]
      rw [← Real.rpow_add htpos, show β + (-1 - σ) = β - 1 - σ by ring]
    calc
      _ = (t / (Nat.totient M : ℝ) - classTheta M t) * w t := by ring
      _ ≤ (K * t ^ β) * w t :=
        mul_le_mul_of_nonneg_right (h t ht.1) (Real.rpow_nonneg htpos.le _)
      _ = _ := by rw [mul_assoc, hr]
  rw [intervalIntegral.integral_sub hm hθ, intervalIntegral.integral_const_mul] at hcomp
  have hcap := hcomp.trans (mul_le_mul_of_nonneg_left (powerKernel_bound hgap hX) hK)
  have hmass : (∫ t in (1:ℝ)..X, t / (Nat.totient M : ℝ) * w t) =
      (X ^ (1 - σ) - 1) / (1 - σ) / (Nat.totient M : ℝ) := main_mass_eval M hσ1 hX
  rw [hmass] at hcap
  have hid : rieszPrimeSum M σ X = (σ * X ^ σ) * ∫ t in (1:ℝ)..X, w t * classTheta M t := by
    rw [intervalIntegral.integral_of_le hX]
    simpa only [w, show -1 - σ = -σ - 1 by ring] using riesz_eq_integral M σ X hpos
  rw [hid]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hβ.trans hgap.le) (Real.rpow_nonneg hpos.le _))
  linarith only [hcap]

theorem normalizedRate_of_finiteLower (M : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (h : FiniteLower M σ) : NormalizedRate M σ := by
  obtain ⟨C,hC⟩ := h
  let μ : ℝ := 1 / (Nat.totient M : ℝ)
  refine ⟨μ + (1 - σ) * C, ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0:ℝ)] with X hx hX
  apply (rate_iff_primeLower M σ X μ (μ + (1 - σ) * C) hσ hσ1 hX).mpr
  have hp : X ^ σ * X ^ (1 - σ) = X := by
    rw [← Real.rpow_add hX, show σ + (1 - σ) = 1 by ring, Real.rpow_one]
  calc
    _ = σ / (1 - σ) * (μ * (X ^ σ * X ^ (1 - σ)) - (μ + (1 - σ) * C) * X ^ σ) := by rw [hp]
    _ = σ * X ^ σ * ((X ^ (1 - σ) - 1) / (1 - σ) / (Nat.totient M : ℝ) - C) := by
      have hcancel : (1 - σ)⁻¹ * (1 - σ) = 1 := inv_mul_cancel₀ (sub_pos.mpr hσ1).ne'
      simp only [μ, div_eq_mul_inv, one_mul]
      linear_combination (-σ * C * X ^ σ) * hcancel
    _ ≤ _ := hx

theorem normalizedRate_of_thetaPower (M : ℕ) {β σ : ℝ} (hβ : 0 ≤ β) (hgap : β < σ)
    (hσ1 : σ < 1) (h : ThetaPowerLower M β) : NormalizedRate M σ :=
  normalizedRate_of_finiteLower M (lt_of_le_of_lt hβ hgap) hσ1
    (finiteLower_of_thetaPower M hβ hgap hσ1 h)

/-- No constants are shared across factorials. Only a cofinal selection of levels enters. -/
def CofinalThetaPower : Prop :=
  ∀ b : ℕ, ∃ j : ℕ, b ≤ j ∧ 3 ≤ j ∧ ∃ β : ℝ, 0 ≤ β ∧ β < sigma j ∧
    ThetaPowerLower j.factorial β

theorem cofinalFiniteLower_of_cofinalThetaPower (h : CofinalThetaPower) : CofinalFiniteLower := by
  intro b
  obtain ⟨j, hb, hj, β, hβ, hgap, hr⟩ := h b
  have hjreal : (3:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hjpos : (0:ℝ) < (j:ℝ) := by linarith
  have hrecip : 1 / (j:ℝ) < 1 / 2 := (div_lt_iff₀ hjpos).mpr (by linarith)
  have hs1 : sigma j < 1 := by unfold sigma; linarith
  exact ⟨j, hb, hj, finiteLower_of_thetaPower _ hβ hgap hs1 hr⟩

theorem hvr_GRH_of_cofinalThetaPower (hp : PolarAtFactorials) (h : CofinalThetaPower) :
    CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis :=
  hvr_GRH_of_finiteLower hp (cofinalFiniteLower_of_cofinalThetaPower h)

end PNTRateTransfer

#print axioms PNTRateTransfer.powerKernel_bound
#print axioms PNTRateTransfer.finiteLower_of_thetaPower
#print axioms PNTRateTransfer.normalizedRate_of_finiteLower
#print axioms PNTRateTransfer.normalizedRate_of_thetaPower
#print axioms PNTRateTransfer.cofinalFiniteLower_of_cofinalThetaPower
#print axioms PNTRateTransfer.hvr_GRH_of_cofinalThetaPower
