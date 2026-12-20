import FRONTIER_PRIME.TripleWeights.Gram
import FRONTIER_PRIME.TripleWeights.Mass
import FRONTIER_PRIME.TripleWeights.Error
import FRONTIER_PRIME.TripleWeights.Scale

/-! A single constant and a single cutoff work simultaneously for both
parts of the original three-form weight requirement. -/
noncomputable section
namespace FrontierPrime.TW
set_option autoImplicit false

private theorem trial_length (X a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ((trialRange X a b).card : ℝ) ≤ 2 * (X : ℝ) / ((a : ℝ) * (b : ℝ)) := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hinterval (n : ℕ) : (Finset.Icc 3 n).card ≤ n := by
    rw [Nat.card_Icc]
    omega
  have hn : (trialRange X a b).card ≤ (2*X)/(a*b) :=
    hinterval ((2*X)/(a*b))
  have hh := (Nat.le_div_iff_mul_le (Nat.mul_pos ha' hb')).mp hn
  apply (le_div_iff₀ (by positivity : 0 < (a : ℝ) * (b : ℝ))).mpr
  exact_mod_cast hh

private theorem inverse_bound (X a b K : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hK : 1 ≤ K) (hL : 4 ≤ Real.log (X : ℝ))
    (hlog : Real.log (X : ℝ) ≤ 60 * Real.log ((K : ℝ)+1)) :
    1 / total (6*a*b*(b+1)) (K^3) ≤
      (60^3 * (27 * U a * U b)) / Real.log (X : ℝ)^3 := by
  have hm := total_pos (six_dvd a b) (one_le_pow₀ hK : 1 ≤ K^3)
  have hl : 0 < Real.log (X : ℝ) := by linarith
  rw [div_le_div_iff₀ hm (pow_pos hl 3), one_mul]
  calc
    _ ≤ (60 * Real.log ((K : ℝ)+1))^3 := pow_le_pow_left₀ hl.le hlog 3
    _ = 60^3 * Real.log ((K : ℝ)+1)^3 := mul_pow _ _ _
    _ ≤ 60^3 * (27 * U a * U b * total (6*a*b*(b+1)) (K^3)) :=
      mul_le_mul_of_nonneg_left (mass_bound a b K ha hb hK) (by norm_num)
    _ = _ := by ring

/-- The factor 2 bounds the interval length, 27 pays for 2 and 3,
and 60³ converts the three harmonic logarithms to log³ X. -/
def uniformCost : ℝ := 2 * 27 * 60^3

theorem construct : TripleWeights := by
  obtain ⟨N,hN⟩ := scales
  refine ⟨uniformCost, by norm_num [uniformCost], N, ?_⟩
  intro X hx a b hab
  obtain ⟨K,hK,hsize,hL,hlog,herr⟩ := hN X hx
  obtain ⟨⟨ha,_⟩,⟨hb,_⟩,_⟩ := mem_multiplierPairs.mp hab
  have hJ : 1 ≤ K^3 := one_le_pow₀ hK
  let p := plan (six_dvd a b) hJ hsize
  refine ⟨p, ?_, ?_⟩
  · have hm := total_pos (six_dvd a b) hJ
    dsimp only [p]
    rw [plan_form a b hJ hsize]
    calc
      _ ≤ (2 * (X : ℝ) / ((a : ℝ) * (b : ℝ))) *
          ((60^3 * (27 * U a * U b)) / Real.log (X : ℝ)^3) :=
        mul_le_mul (trial_length X a b ha hb) (inverse_bound X a b K ha hb hK hL hlog)
          (div_nonneg (by norm_num) hm.le) (by positivity)
      _ = uniformCost * tripleCost X a b := by
        unfold uniformCost tripleCost unitCost price
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  · intro d hd e he
    have hc : 0 ≤ tripleCost X a b :=
      mul_nonneg (unitCost_nonneg hL 3) (mul_nonneg (price_nonneg a) (price_nonneg b))
    calc
      _ ≤ (p.level : ℝ)^4 * (10 * (p.level : ℝ)^2) :=
        mul_le_mul_of_nonneg_left
          (error_le X a b p.level d e (p.support d hd) (p.support e he)) (by positivity)
      _ = 10 * (K : ℝ)^18 := by
        change (((K^3 : ℕ) : ℝ)^4 * (10 * ((K^3 : ℕ) : ℝ)^2)) = _
        rw [Nat.cast_pow]
        ring
      _ ≤ 20 * tripleCost X a b := herr a b hab
      _ ≤ uniformCost * tripleCost X a b :=
        mul_le_mul_of_nonneg_right (by norm_num [uniformCost]) hc

end FrontierPrime.TW
end
