import AttackOnTPC.RHTPC.Spine.MellinRates

/-!
# The original logarithmic energy test

Transfer the uniform lower bound for the integer deficit to the unrounded
logarithmic signal. Summing the sample error costs at most K X². The
power gap absorbs this loss before Cauchy–Schwarz is applied.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

theorem deficitPower_of_rates (h : MellinRates) (hf : ¬ _root_.RiemannHypothesis) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℕ in atTop, (X : ℝ)^((5 : ℝ) / 2 + δ) ≤ deficit X :=
  power_of_deficitRatio (deficitRatio_of_packetGap (packetGap_of_coefficients
    (coefficients_of_rates h))) hf

def logDeficit (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 X, max 0 (-logSignal n)

theorem deficit_le_logDeficit (X : ℕ) :
    deficit X ≤ logDeficit X + sampleConstant * (X : ℝ)^2 := by
  have hc : ((Finset.Icc 2 X).card : ℝ) ≤ (X : ℝ) := by
    rw [Nat.card_Icc]
    exact Nat.cast_le.mpr (by omega)
  have hk := sampleConstant_nonneg
  calc
    _ ≤ ∑ n ∈ Finset.Icc 2 X, (max 0 (-logSignal n) + sampleConstant * (X : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
      have he := (abs_le.mp (sample_approx n hl)).2.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hk)
      apply max_le
      · exact add_nonneg (le_max_left _ _) (mul_nonneg hk (Nat.cast_nonneg X))
      · linarith only [he,le_max_right (0:ℝ) (-logSignal n)]
    _ = logDeficit X + ((Finset.Icc 2 X).card : ℝ) * (sampleConstant * (X:ℝ)) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,logDeficit]
    _ ≤ logDeficit X + (X:ℝ) * (sampleConstant * (X:ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (mul_nonneg hk (Nat.cast_nonneg X)))
    _ = _ := by ring

theorem logDeficit_sq_le (X : ℕ) : (logDeficit X)^2 ≤ (X:ℝ) * logEnergy X := by
  have hc : ((Finset.Icc 2 X).card : ℝ) ≤ (X : ℝ) := by
    rw [Nat.card_Icc]
    exact Nat.cast_le.mpr (by omega)
  have he : 0 ≤ logEnergy X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc he)
  simpa only [logDeficit, logEnergy, one_mul, one_pow, Finset.sum_const,
    nsmul_eq_mul, mul_one] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 2 X) (fun _ => (1 : ℝ))
      (fun m => max 0 (-logSignal m)))

theorem mellinGrowth_of_rates (h : MellinRates) : MellinGrowth := by
  intro hf
  obtain ⟨δ,hδ,hl⟩ := deficitPower_of_rates h hf
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hl, ht.eventually (eventually_ge_atTop (1+sampleConstant)),
    eventually_ge_atTop (1:ℕ)] with X hX hK h1
  have hx : (1:ℝ) ≤ X := by exact_mod_cast h1
  have hp := zero_lt_one.trans_le hx
  let a : ℝ := 5/2 + δ/2
  have h2 : (X:ℝ)^2 ≤ (X:ℝ)^a := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by unfold a; push_cast; linarith)
  have hbig : (1+sampleConstant)*(X:ℝ)^a ≤ deficit X := by
    refine (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hp.le a)).trans ?_
    rw [← Real.rpow_add hp, show δ/2+a = 5/2+δ by unfold a; ring]
    exact hX
  have hg : (X:ℝ)^a ≤ logDeficit X := by
    linarith only [hbig, deficit_le_logDeficit X, mul_le_mul_of_nonneg_left h2 sampleConstant_nonneg]
  have hs := (pow_le_pow_left₀ (Real.rpow_nonneg hp.le a) hg 2).trans (logDeficit_sq_le X)
  apply le_of_mul_le_mul_left _ hp
  rw [← Real.rpow_mul_natCast hp.le, show a * ((2:ℕ):ℝ) = 1 + (4+δ) by
    unfold a; push_cast; ring, Real.rpow_add hp, Real.rpow_one] at hs
  exact hs

end AttackOnTPC.RHTPC
