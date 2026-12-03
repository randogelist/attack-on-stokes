import PrimePowers
import RateTransfer
import IdentityClosure

noncomputable section

namespace NativeGRHRate

open Filter GRHReorg.SignedLandau NativePrimeBridge NativePrimeProbe

/-- A fixed-modulus bound for the centered prime-power count in the class of one. -/
def ClassPsiEstimate (M : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
    |classPsi M x - x / (Nat.totient M : ℝ)| ≤ C * Real.sqrt x * (1 + Real.log x)^2

private theorem sqrt_logSquared_le_power {x ε : ℝ} (hx1 : 1 ≤ x) (hε : 0 < ε) :
    Real.sqrt x * (1 + Real.log x)^2 ≤ (1 + ε⁻¹)^2 * x ^ (1 / 2 + (ε + ε)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hLog : 1 + Real.log x ≤ (1 + ε⁻¹) * x ^ ε := by
    calc
      _ ≤ x ^ ε + x ^ ε / ε :=
        add_le_add (Real.one_le_rpow hx1 hε.le) (Real.log_le_rpow_div hx0.le hε)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hSquare := pow_le_pow_left₀ (show 0 ≤ 1 + Real.log x by linarith [Real.log_nonneg hx1]) hLog 2
  have hprod : Real.sqrt x * (x ^ ε)^2 = x ^ (1 / 2 + (ε + ε)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_add hx0 (1 / 2) (ε + ε), Real.rpow_add hx0 ε ε, pow_two]
  calc
    _ ≤ Real.sqrt x * ((1 + ε⁻¹) * x ^ ε)^2 :=
      mul_le_mul_of_nonneg_left hSquare (Real.sqrt_nonneg x)
    _ = _ := by
      rw [mul_pow]
      linear_combination (1 + ε⁻¹)^2 * hprod

/-- A one-sided power estimate at every real cutoff from one onwards, with a
constant allowed to depend on both the fixed modulus and the exponent. -/
theorem psiPowerLower_of_classPsi (M : ℕ) {δ : ℝ} (hδ : 0 < δ) (h : ClassPsiEstimate M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t →
      t / (Nat.totient M : ℝ) - classPsi M t ≤ K * t ^ (1 / 2 + δ) := by
  obtain ⟨C, hC, hψ⟩ := h
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 hψ
  let K₀ : ℝ := C * (1 + (δ / 2)⁻¹)^2
  let K := max K₀ (max 0 (A / (Nat.totient M : ℝ)))
  have hK : 0 ≤ K := (le_max_left 0 _).trans (le_max_right K₀ _)
  refine ⟨K, hK, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  by_cases hAt : A ≤ t
  · have hkernel := sqrt_logSquared_le_power ht (show 0 < δ / 2 by linarith)
    rw [show δ / 2 + δ / 2 = δ by ring] at hkernel
    have err := (abs_le.mp (hA t hAt)).1
    calc
      _ ≤ C * (Real.sqrt t * (1 + Real.log t)^2) := by
        rw [← mul_assoc]
        linarith only [err]
      _ ≤ C * ((1 + (δ / 2)⁻¹)^2 * t ^ (1 / 2 + δ)) :=
        mul_le_mul_of_nonneg_left hkernel hC
      _ = K₀ * t ^ (1 / 2 + δ) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left K₀ _) (Real.rpow_nonneg ht0 _)
  · calc
      _ ≤ t / (Nat.totient M : ℝ) := sub_le_self _ (NativeClassEuler.classPsi_nonneg M t)
      _ ≤ A / (Nat.totient M : ℝ) :=
        div_le_div_of_nonneg_right (le_of_not_ge hAt) (Nat.cast_nonneg _)
      _ ≤ K := (le_max_right 0 _).trans (le_max_right K₀ _)
      _ ≤ K * t ^ (1 / 2 + δ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow ht (show (0 : ℝ) ≤ 1 / 2 + δ by linarith)) hK

/-- Remove higher prime powers with the uniform correction already checked in v6. -/
theorem thetaPower_of_classPsi (M : ℕ) {ε : ℝ} (hε : 0 < ε) (h : ClassPsiEstimate M) :
    PNTRateTransfer.ThetaPowerLower M (1 / 2 + (ε + ε)) := by
  obtain ⟨C, _, hψ⟩ := psiPowerLower_of_classPsi M (add_pos hε hε) h
  obtain ⟨B, hB, hpp⟩ := classPsi_sub_classTheta_sqrt
  refine ⟨C + B, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hRoot : Real.sqrt x ≤ x ^ (1 / 2 + (ε + ε)) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  calc
    x / (Nat.totient M : ℝ) - classTheta M x =
        (x / (Nat.totient M : ℝ) - classPsi M x) + (classPsi M x - classTheta M x) := by ring
    _ ≤ C * x ^ (1 / 2 + (ε + ε)) + B * x ^ (1 / 2 + (ε + ε)) :=
      add_le_add (hψ x hx1) ((hpp M x).trans (mul_le_mul_of_nonneg_left hRoot hB))
    _ = (C + B) * x ^ (1 / 2 + (ε + ε)) := (add_mul _ _ _).symm

theorem cofinalRate_of_classPsi (h : ∀ (M : ℕ) [NeZero M], ClassPsiEstimate M) :
    CofinalNormalizedRate := by
  intro b
  let j := max b 3
  have hj : 3 ≤ j := le_max_right b 3
  have hjr : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hs : 1 / 2 < sigma j := by
    unfold sigma
    linarith [one_div_pos.mpr hj0]
  have hs1 : sigma j < 1 := by
    have hrecip : 1 / (j : ℝ) < 1 / 2 := (div_lt_iff₀ hj0).mpr (by linarith)
    unfold sigma
    linarith
  let ε : ℝ := (sigma j - 1 / 2) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  letI : NeZero j.factorial := ⟨Nat.factorial_ne_zero j⟩
  refine ⟨j, le_max_left b 3, hj, ?_⟩
  apply PNTRateTransfer.normalizedRate_of_thetaPower j.factorial (β := 1 / 2 + (ε + ε))
  · linarith
  · dsimp only [ε]
    linarith
  · exact hs1
  · exact thetaPower_of_classPsi _ hε (h _)

theorem textbookGRH_of_classPsi (h : ∀ (M : ℕ) [NeZero M], ClassPsiEstimate M) :
    CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis :=
  PNTPolar.textbookGRH_of_normalizedRate (cofinalRate_of_classPsi h)

end NativeGRHRate

end

#print axioms NativeGRHRate.psiPowerLower_of_classPsi
#print axioms NativeGRHRate.thetaPower_of_classPsi
#print axioms NativeGRHRate.cofinalRate_of_classPsi
#print axioms NativeGRHRate.textbookGRH_of_classPsi
