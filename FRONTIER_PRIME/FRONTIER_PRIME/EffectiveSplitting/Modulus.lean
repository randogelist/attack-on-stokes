import FRONTIER_PRIME.EffectiveSplitting.Interval
import FRONTIER_PRIME.EffectiveSplitting.Center
import FRONTIER_PRIME.EffectiveSplitting.Height
import FRONTIER_PRIME.EffectiveSplitting.Cost
import FRONTIER_PRIME.EffectiveSplitting.Absorb
import FRONTIER_PRIME.SplitWeights.Distribution

/-!
# The same center at every modulus

The factorization of the degree gives the prescribed totient density.
The uniform error is first bounded by a constant times sqrt(X) log(X)^5 n.
The integer scale from TripleWeights absorbs all five logarithms.
-/

namespace FrontierPrime.ES
set_option autoImplicit false

theorem degree_bound (arith : FieldBounds) {X m n : ℕ} (hm : eligible X m)
    (hn : 1 ≤ n) (hs : Squarefree n) (hc : Nat.Coprime n m)
    (hmx : (m : ℝ) ≤ 2 * Real.log (X : ℝ)) :
    (degreeK m n : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 2 * (n : ℝ) := by
  have hd : degreeK m n ≤ m ^ 2 * n := by
    rw [arith.factor m n hm.1 hm.2.2 hn hs hc]
    exact Nat.mul_le_mul (arith.upper m hm.1 hm.2.2) (Nat.totient_le n)
  calc
    _ ≤ (m : ℝ) ^ 2 * (n : ℝ) := by exact_mod_cast hd
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hmx 2) (Nat.cast_nonneg _)

theorem center_factor (arith : FieldBounds) {X m n : ℕ} (hm : eligible X m)
    (hn : 1 ≤ n) (hs : Squarefree n) (hc : Nat.Coprime n m) :
    liWindow X m / (degreeK m 1 : ℝ) * (n.totient : ℝ)⁻¹ =
      liPart (m * X + 1) (m * (2 * X) + 1) / (degreeK m n : ℝ) := by
  rw [arith.factor m n hm.1 hm.2.2 hn hs hc, Nat.cast_mul, ← div_div]
  exact (div_eq_mul_inv _ _).symm

theorem absorb_window {X K m n : ℕ} {A C B : ℝ}
    (hX : 1 ≤ X) (hl : 4 ≤ Real.log (X : ℝ)) (hm : eligible X m)
    (hn : 1 ≤ n) (hnx : n ^ 10 ≤ X)
    (ha : 0 < A) (hc : 0 < C) (hb : 0 < B)
    (hB : 192 * C * (A + 1) * 60 ^ 5 ≤ B)
    (hkx : (K : ℝ) ^ 50 ≤ (X : ℝ)) (hlk : Real.log (X : ℝ) ≤ 60 * (K : ℝ))
    (hD : (degreeK m n : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 2 * (n : ℝ))
    (hΔ : logDiscK m n ≤ A * (degreeK m n : ℝ) * Real.log (2 * (m : ℝ) * (n : ℝ)))
    {U : ℝ} (hu : 0 ≤ U) (hu' : U ≤ C * errorSize m n (m * (2 * X) + 1)) :
    U ^ 5 ≤ B ^ 5 * (X : ℝ) ^ 3 * (n : ℝ) ^ 5 := by
  obtain ⟨_,hv,hh,hlog⟩ := window_height hX hl hm hn hnx
  have hL : 0 ≤ Real.log (X : ℝ) := by linarith
  have hδ := hΔ.trans (mul_le_mul_of_nonneg_left hlog
    (mul_nonneg ha.le (Nat.cast_nonneg _)))
  have hh0 := log_height_nonneg (show 1 ≤ m * (2 * X) + 1 by omega)
  have he := error_cost (Nat.cast_nonneg X) (Nat.cast_nonneg _) hl hh0 ha.le hc.le
    (Nat.cast_nonneg n) (Nat.cast_nonneg (degreeK m n)) (logDisc_nonneg m n)
    hv hh hD hδ
  apply window_absorb_error (Nat.cast_nonneg X) (Nat.cast_nonneg K)
    (Nat.cast_nonneg n) hb.le hu hkx
  calc
    U ≤ C * errorSize m n (m * (2 * X) + 1) := hu'
    _ = C * Real.sqrt ((m * (2 * X) + 1 : ℕ) : ℝ) *
        Real.log (2 * ((m * (2 * X) + 1 : ℕ) : ℝ)) *
        (logDiscK m n + (degreeK m n : ℝ) * Real.log (2 * ((m * (2 * X) + 1 : ℕ) : ℝ))) := by
          unfold errorSize
          ring
    _ ≤ 192 * C * (A + 1) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 5 * (n : ℝ) := he
    _ ≤ 192 * C * (A + 1) * Real.sqrt (X : ℝ) * (60 * (K : ℝ)) ^ 5 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hlk 5) (by positivity))
        (Nat.cast_nonneg n)
    _ = (192 * C * (A + 1) * 60 ^ 5) * Real.sqrt (X : ℝ) * (K : ℝ) ^ 5 * (n : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _)) (by positivity)) (Nat.cast_nonneg n)

/-- Only the restricted zero law is used here. Both constants are fixed
before the large parameter, the multiplier and the progression modulus. -/
theorem modulus_bridge (arith : FieldBounds) (count : EffectiveBinomialCount)
    (law : KummerLaw) : SplitModulusEstimate := by
  obtain ⟨A,hA,hdisc⟩ := arith.disc
  obtain ⟨C,hC,hcount⟩ := count
  obtain ⟨N,hN⟩ := TW.scales
  let B : ℝ := max 2 (192 * C * (A + 1) * 60 ^ 5)
  have h2 : 2 ≤ B := le_max_left _ _
  have hB : 0 < B := by linarith
  refine ⟨B,hB,N,?_⟩
  intro X hx m hm
  obtain ⟨K,hK,hsize,hL,hlog,_⟩ := hN X hx
  obtain ⟨hX,hkx,hlk⟩ := small_scale hK hsize hlog
  refine ⟨liWindow X m / (degreeK m 1 : ℝ), ?_, ?_⟩
  · have hL0 : 0 < Real.log (X : ℝ) := by linarith
    have hscale : 0 ≤ splitScale X m := by unfold splitScale; positivity
    exact (center_bound hX hL hm.1 (arith.lower m hm.1 hm.2.2)).trans
      (mul_le_mul_of_nonneg_right h2 hscale)
  intro n hn hnx hs hc
  have hnX := modulus_le_window hn hnx
  obtain ⟨hmu,hnu,huv⟩ := window_start hX hm.1 hnX
  have hrh := field_line law hm.1 hm.2.2 hn hs hc
  have hw := hcount m n hm.1 hm.2.2 hn hs hc hrh _ _ hmu hnu huv
  have hd := degree_bound arith hm hn hs hc (window_height hX hL hm hn hnx).1
  have hδ := hdisc m n hm.1 hm.2.2 hn hs hc
  rw [progression_split_count hX hm.1 hn hnX hc, center_factor arith hm hn hs hc]
  exact absorb_window hX hL hm hn hnx hA hC hB (le_max_right _ _) hkx hlk hd hδ
    (abs_nonneg _) hw

end FrontierPrime.ES
