import RieszRoute

set_option maxHeartbeats 6000000

/-! Higher prime powers change the signed primitive by a bounded quantity
at every exponent above one half. The implied constant is uniform in M. -/

noncomputable section

namespace NativePrimeBridge
open Filter MeasureTheory NativePrimeProbe GRHReorg.SignedLandau
open scoped BigOperators Topology

private lemma correction_weight_nonneg (M n : ℕ) : 0 ≤ primeWeight M n := by
  unfold primeWeight
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  · exact le_rfl

private lemma correction_theta_mono (M : ℕ) : Monotone (classTheta M) := by
  intro x y h
  unfold classTheta
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor h))
    (fun n _ _ => correction_weight_nonneg M n)

private lemma correction_psi_mono (M : ℕ) : Monotone (classPsi M) := by
  intro x y h
  unfold classPsi
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor h))
  intro n _ _
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

private lemma correction_main_mass (M : ℕ) {σ X : ℝ} (hσ1 : σ < 1) (hX : 1 ≤ X) :
    (∫ t in (1 : ℝ)..X, t / (Nat.totient M : ℝ) * t ^ (-1 - σ)) =
      (X ^ (1 - σ) - 1) / (1 - σ) / (Nat.totient M : ℝ) := by
  calc
    _ = ∫ t in (1 : ℝ)..X, t ^ (-σ) / (Nat.totient M : ℝ) := by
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

/-- Restricting the non-prime part of the von Mangoldt measure to one residue
class only decreases it. -/
theorem classPsi_sub_classTheta_le_all (M : ℕ) (x : ℝ) :
    classPsi M x - classTheta M x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  classical
  have hset : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  unfold classTheta classPsi
  rw [hset]
  simp only [Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 ⌊x⌋₊)]
  simp only [primeWeight, Nat.not_prime_zero, false_and, if_false,
    ArithmeticFunction.map_zero, zero_add]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro n _
  by_cases hp : n.Prime <;> by_cases hc : n % M = 1 % M <;>
    simp [hp, hc, ArithmeticFunction.vonMangoldt_apply_prime, ArithmeticFunction.vonMangoldt_nonneg]

theorem classPsi_sub_classTheta_sqrt :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (x : ℝ), classPsi M x - classTheta M x ≤ C * Real.sqrt x := by
  obtain ⟨c, hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  exact ⟨max c 0, le_max_right _ _, fun M x =>
    (classPsi_sub_classTheta_le_all M x).trans ((hc x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg x)))⟩

/-- The contribution from higher prime powers has bounded weighted integral
on every upper cutoff, with one bound for every modulus. -/
theorem primePowerIntegral_bounded {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ K : ℝ, ∀ (M : ℕ) (X : ℝ), 1 ≤ X →
      (∫ t in (1 : ℝ)..X, (classPsi M t - classTheta M t) * t ^ (-1 - σ)) ≤ K := by
  obtain ⟨C, hC, hc⟩ := classPsi_sub_classTheta_sqrt
  let r : ℝ := 1 / 2 + (-1 - σ)
  have hr : r < -1 := by dsimp [r]; linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hr (show (0 : ℝ) < 1 by norm_num)).const_mul C
  refine ⟨∫ t in Set.Ioi (1 : ℝ), C * t ^ r, ?_⟩
  intro M X hX
  have hcont (e : ℝ) : ContinuousOn (fun t : ℝ => t ^ e) (Set.uIcc 1 X) := by
    rw [Set.uIcc_of_le hX]
    intro t ht
    exact (Real.continuousAt_rpow_const t e (.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  have hiL : IntervalIntegrable
      (fun t : ℝ => (classPsi M t - classTheta M t) * t ^ (-1 - σ)) volume 1 X :=
    ((correction_psi_mono M).intervalIntegrable.sub (correction_theta_mono M).intervalIntegrable).mul_continuousOn
      (hcont _)
  have hiR : IntervalIntegrable (fun t : ℝ => C * t ^ r) volume 1 X :=
    (continuousOn_const.mul (hcont r)).intervalIntegrable
  calc
    _ ≤ ∫ t in (1 : ℝ)..X, C * t ^ r := by
      apply intervalIntegral.integral_mono_on hX hiL hiR
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      calc
        _ ≤ (C * Real.sqrt t) * t ^ (-1 - σ) :=
          mul_le_mul_of_nonneg_right (hc M t) (Real.rpow_nonneg ht0.le _)
        _ = _ := by rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add ht0]
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hX]
      apply setIntegral_mono_set hi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _)
      · exact Set.Ioc_subset_Ioi_self.eventuallyLE

/-- Converting the bounded prime-power primitive back into an ordinary-prime
lower bound. This direction uses the uniform higher-prime-power estimate. -/
theorem finiteLower_of_boundedPrimitive (M : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1)
    (h : BoundedPrimitive M σ) : FiniteLower M σ := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨K, hK⟩ := primePowerIntegral_bounded hσ
  refine ⟨B + K, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually hB, eventually_ge_atTop (1 : ℝ)] with X hb hX
  have hpos : 0 < X := zero_lt_one.trans_le hX
  have hs0 : 0 < σ := by linarith
  change (∫ t in (1 : ℝ)..Real.exp (Real.log X),
    (t / (Nat.totient M : ℝ) - classPsi M t) * t ^ (-1 - σ)) ≤ B at hb
  rw [Real.exp_log hpos] at hb
  let w := fun t : ℝ => t ^ (-1 - σ)
  have hw : ContinuousOn w (Set.uIcc 1 X) := by
    rw [Set.uIcc_of_le hX]
    intro t ht
    exact (Real.continuousAt_rpow_const t (-1 - σ) (.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  have hm : IntervalIntegrable (fun t : ℝ => t / (Nat.totient M : ℝ) * w t) volume 1 X :=
    (((continuous_id.div_const _).continuousOn).mul hw).intervalIntegrable
  have hψ : IntervalIntegrable (fun t : ℝ => classPsi M t * w t) volume 1 X :=
    (correction_psi_mono M).intervalIntegrable.mul_continuousOn hw
  have hθ : IntervalIntegrable (fun t : ℝ => classTheta M t * w t) volume 1 X :=
    (correction_theta_mono M).intervalIntegrable.mul_continuousOn hw
  change (∫ t in (1 : ℝ)..X, (t / (Nat.totient M : ℝ) - classPsi M t) * w t) ≤ B at hb
  simp_rw [sub_mul] at hb
  rw [intervalIntegral.integral_sub hm hψ] at hb
  change (∫ t in (1 : ℝ)..X, t / (Nat.totient M : ℝ) * t ^ (-1 - σ)) - _ ≤ B at hb
  rw [correction_main_mass M hσ1 hX] at hb
  have hk := hK M X hX
  change (∫ t in (1 : ℝ)..X, (classPsi M t - classTheta M t) * w t) ≤ K at hk
  simp_rw [sub_mul] at hk
  rw [intervalIntegral.integral_sub hψ hθ] at hk
  have hid : rieszPrimeSum M σ X = σ * X ^ σ * ∫ t in (1 : ℝ)..X, classTheta M t * w t := by
    rw [intervalIntegral.integral_of_le hX]
    simpa only [w, show -1 - σ = -σ - 1 by ring, mul_comm (classTheta M _)]
      using riesz_eq_integral M σ X hpos
  rw [hid]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hs0.le (Real.rpow_nonneg hpos.le σ))
  linarith only [hb, hk]

theorem normalizedRate_of_finiteLower (M : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (h : FiniteLower M σ) : NormalizedRate M σ := by
  obtain ⟨B, hB⟩ := h
  let μ : ℝ := 1 / (Nat.totient M : ℝ)
  refine ⟨μ + (1 - σ) * B, ?_⟩
  filter_upwards [hB, eventually_gt_atTop (0 : ℝ)] with X hb hX
  apply (rate_iff_primeLower M σ X μ _ hσ hσ1 hX).2
  have hp : X ^ σ * X ^ (1 - σ) = X := by
    rw [← Real.rpow_add hX, show σ + (1 - σ) = 1 by ring, Real.rpow_one]
  calc
    _ = σ / (1 - σ) * (μ * (X ^ σ * X ^ (1 - σ)) -
        (μ + (1 - σ) * B) * X ^ σ) := by rw [hp]
    _ = σ * X ^ σ * ((X ^ (1 - σ) - 1) / (1 - σ) / (Nat.totient M : ℝ) - B) := by
      dsimp [μ]
      by_cases hm : (Nat.totient M : ℝ) = 0
      · simp [hm] <;> field_simp [(sub_pos.mpr hσ1).ne'] <;> ring
      · field_simp [hm, (sub_pos.mpr hσ1).ne'] <;> ring
    _ ≤ _ := hb

theorem finiteLower_iff_boundedPrimitive (M : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) :
    FiniteLower M σ ↔ BoundedPrimitive M σ :=
  ⟨boundedPrimitive_of_finiteLower M (by linarith) hσ1,
    finiteLower_of_boundedPrimitive M hσ hσ1⟩

/-- Both directions, including removal of the higher prime powers. -/
theorem normalizedRate_iff_boundedPrimitive (M : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) :
    NormalizedRate M σ ↔ BoundedPrimitive M σ :=
  ⟨fun h => (finiteLower_iff_boundedPrimitive M hσ hσ1).mp
    (finiteLower_of_normalizedRate M (by linarith) hσ1 h),
   fun h => normalizedRate_of_finiteLower M (by linarith) hσ1
     (finiteLower_of_boundedPrimitive M hσ hσ1 h)⟩

end NativePrimeBridge
end

#print axioms NativePrimeBridge.classPsi_sub_classTheta_sqrt
#print axioms NativePrimeBridge.primePowerIntegral_bounded
#print axioms NativePrimeBridge.finiteLower_iff_boundedPrimitive
#print axioms NativePrimeBridge.normalizedRate_iff_boundedPrimitive
