import CyclotomicProduct
import ClassRate

noncomputable section
namespace NativeGRHCyclotomic

open MeasureTheory GRHReorg.SignedLandau NativeClassEuler

/-- A one-sided power bound for the logarithm of the finite product. The constant
is local to M and β. The error in the product logarithm has exponent 1 + β. -/
def ProductLower (M : ℕ) (β : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
    ((N : ℝ)^2 - 1) / (2 * (Nat.totient M : ℝ)) - K * (N : ℝ) ^ (1 + β) ≤
      Real.log (product M N)

private theorem deficit_int (M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => t / (Nat.totient M : ℝ) - classPsi M t) volume a b :=
  ((continuous_id.div_const _).intervalIntegrable a b).sub (classPsi_monotone M).intervalIntegrable

theorem integratedDeficit_nat (M N : ℕ) (hN : 1 ≤ N) :
    (∫ t in (1 : ℝ)..(N : ℝ), t / (Nat.totient M : ℝ) - classPsi M t) =
      ((N : ℝ)^2 - 1) / (2 * (Nat.totient M : ℝ)) - Real.log (product M N) := by
  have hlin : IntervalIntegrable (fun t : ℝ => t / (Nat.totient M : ℝ)) volume 1 (N : ℝ) :=
    (continuous_id.div_const (Nat.totient M : ℝ)).intervalIntegrable _ _
  have hψ : IntervalIntegrable (classPsi M) volume 1 (N : ℝ) :=
    (classPsi_monotone M).intervalIntegrable
  have hmain : (∫ t in (1 : ℝ)..(N : ℝ), t / (Nat.totient M : ℝ)) =
      ((N : ℝ)^2 - 1) / (2 * (Nat.totient M : ℝ)) := by
    calc
      _ = (∫ t in (1 : ℝ)..(N : ℝ), t) / (Nat.totient M : ℝ) :=
        intervalIntegral.integral_div (Nat.totient M : ℝ) (fun t : ℝ => t)
      _ = _ := by rw [integral_id, one_pow, div_div]
  calc
    _ = (∫ t in (1 : ℝ)..(N : ℝ), t / (Nat.totient M : ℝ)) -
        (∫ t in (1 : ℝ)..(N : ℝ), classPsi M t) :=
      intervalIntegral.integral_sub hlin hψ
    _ = _ := by rw [hmain, log_product_eq_integral M N hN]

/-- Integrating a fixed-modulus Chebyshev error gives the desired estimate at
every integer, hence also at fourth powers. -/
theorem productLower_of_classPsi (M : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hψ : NativeGRHRate.ClassPsiEstimate M) : ProductLower M (1/2 + δ) := by
  obtain ⟨K, hK, hb⟩ := NativeGRHRate.psiPowerLower_of_classPsi M hδ hψ
  let β : ℝ := 1/2 + δ
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  refine ⟨K, hK, ?_⟩
  intro N hN
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := zero_lt_one.trans_le hNr
  have hi : (∫ t in (1:ℝ)..(N:ℝ), t / (Nat.totient M : ℝ) - classPsi M t)
      ≤ ∫ _ in (1:ℝ)..(N:ℝ), K * (N:ℝ)^β := by
    apply intervalIntegral.integral_mono_on hNr (deficit_int M _ _) intervalIntegrable_const
    intro t ht
    exact (hb t ht.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans ht.1) ht.2 hβ) hK)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have he : (N:ℝ) * (K * (N:ℝ)^β) = K * (N:ℝ)^(1+β) := by
    rw [Real.rpow_add hN0 (1 : ℝ) β, Real.rpow_one]
    ring
  have bound := hi.trans (mul_le_mul_of_nonneg_right
    (show (N:ℝ) - 1 ≤ N by linarith) (mul_nonneg hK (Real.rpow_nonneg hN0.le β)))
  rw [he, integratedDeficit_nat M N hN] at bound
  change _ - K * (N:ℝ)^(1+β) ≤ _
  linarith only [bound]

/-- Recover the real-cutoff bound from the integer products. On the interval
from floor(x) to x the positive increment is at most x/φ(M). -/
theorem integratedDeficit_of_productLower (M : ℕ) [NeZero M] {β : ℝ}
    (hβ : 0 ≤ β) (hP : ProductLower M β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 1 ≤ x →
      (∫ t in (1:ℝ)..x, t / (Nat.totient M : ℝ) - classPsi M t) ≤ B*x^(1+β) := by
  obtain ⟨K,hK,hP⟩ := hP
  refine ⟨K+1, by linarith, ?_⟩
  intro x hx
  let N := ⌊x⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hx0 := zero_le_one.trans hx
  have hNx : (N:ℝ) ≤ x := Nat.floor_le hx0
  have hfloor : x < (N:ℝ) + 1 := Nat.lt_floor_add_one x
  have hstep : x - (N:ℝ) ≤ 1 := by linarith
  have hφ : (1:ℝ) ≤ (Nat.totient M : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M.totient)
  have hshort : (∫ t in (N:ℝ)..x, t / (Nat.totient M : ℝ) - classPsi M t)
      ≤ ∫ _ in (N:ℝ)..x, x := by
    apply intervalIntegral.integral_mono_on hNx (deficit_int M _ _) intervalIntegrable_const
    intro t ht
    have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht.1
    exact (sub_le_self _ (classPsi_nonneg M t)).trans ((div_le_self ht0 hφ).trans ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hshort
  have hshort' := hshort.trans (mul_le_mul_of_nonneg_right hstep hx0)
  rw [one_mul] at hshort'
  have hpow : 0 ≤ 1 + β := by linarith
  have hmono := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg N) hNx hpow) hK
  have hxpow : x ≤ x^(1+β) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx (show (1:ℝ) ≤ 1+β by linarith))
  have hp := hP N hN
  rw [← intervalIntegral.integral_add_adjacent_intervals (deficit_int M 1 (N:ℝ))
       (deficit_int M (N:ℝ) x), integratedDeficit_nat M N hN]
  linarith only [hshort',hp,hmono,hxpow]

end NativeGRHCyclotomic
end

#print axioms NativeGRHCyclotomic.productLower_of_classPsi
#print axioms NativeGRHCyclotomic.integratedDeficit_of_productLower
