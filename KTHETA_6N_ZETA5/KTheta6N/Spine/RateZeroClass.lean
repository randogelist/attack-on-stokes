import KTheta6N.Spine.RateMeshClose
import KTheta6N.Spine.RateDiscreteClose

/-! First-round candidate for the actual frozen middle-prime comparison.
All bodies require the external Windows Lean build and theorem-level audit.
No global profile/certificate or middle-rate endpoint is claimed. -/

open Finset Filter Topology MeasureTheory
open scoped BigOperators
namespace KTheta.RateFirst
noncomputable section

/-- The zero class consists precisely of positive multiples of the modulus. -/
theorem classCount_zero (m p : ℕ) (hp : 0 < p) :
    (Normalization.Profile.classCount m p 0 : ℤ) = ((m / p : ℕ) : ℤ) := by
  classical
  have hset : (Finset.Icc 1 m).filter
      (fun a : ℕ => a % p = 0 % p ∨ (a+0) % p = 0) =
      (Finset.Ioc 0 m).filter (fun a => a ≡ 0 [MOD p]) := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha, hz⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp ha
      have hz' : a % p = 0 := by
        simpa only [Nat.zero_mod, Nat.add_zero, or_self] using hz
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_Ioc.mpr ⟨by omega, ham⟩
      · simpa only [Nat.ModEq, Nat.zero_mod] using hz'
    · intro ha
      obtain ⟨ha, hz⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha0, ham⟩ := Finset.mem_Ioc.mp ha
      have hz' : a % p = 0 := by
        simpa only [Nat.ModEq, Nat.zero_mod] using hz
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_Icc.mpr ⟨by omega, ham⟩
      · simpa only [Nat.zero_mod, Nat.add_zero, or_self] using hz' 
  have h := Nat.Ioc_filter_modEq_card 0 m hp 0
  have hfloor : (⌊(m : ℚ)/(p : ℚ)⌋ : ℤ) = ((m/p : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv]
  unfold Normalization.Profile.classCount
  rw [hset]
  simp only [Nat.cast_zero, sub_zero, zero_div, Int.floor_zero] at h
  rw [hfloor, max_eq_left (by positivity)] at h
  exact h

/-- The zero-class deficit is nonnegative, as a sum of positive slots. -/
theorem zero_deficit_nonneg (n p : ℕ) :
    0 ≤ Normalization.Profile.middleDeficit n p 0 := by
  rw [Phase6Middle.middleDeficit_eq_slot_sum]
  apply Finset.sum_nonneg
  intro l hl
  exact le_max_left _ _

/-- The exceptional zero class has the same uniform cap as the ordinary
classes in the actual middle-prime band. -/
theorem zero_deficit_le (n p : ℕ) (hp : 0 < p) (hband : n < 108*p) :
    Normalization.Profile.middleDeficit n p 0 ≤ 4000000 := by
  have hq := (Frontier.Rate.middle_quotient_bounds n p hp hband).2.1
  have hqz : (((8*n)/p : ℕ) : ℤ) ≤ 863 := by exact_mod_cast hq
  have hlevel := Phase7.Rates.middleLevel_le n p hp hband
  have hncount : 0 ≤ (Normalization.Profile.classCount n p 0 : ℤ) := by positivity
  have hoffset : Normalization.Profile.middleOffset n p 0 ≤ 3671 := by
    unfold Normalization.Profile.middleOffset Normalization.Profile.alpha
    simp only [Normalization.Profile.classScale, if_true, Int.ofNat_eq_natCast,
      classCount_zero (8*n) p hp]
    try simp only [Int.ofNat_eq_natCast] at hqz hncount hlevel ⊢
    omega
  exact Phase6.Rates.zero_frozen_deficit_le n p hoffset


end
end KTheta.RateFirst
