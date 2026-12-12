import KTheta6N.Spine.KThetaHighPairs

/-! Candidate isolation of the unique p-divisible summand in the high-band
fifth harmonic number. It does not prove a determinant valuation bound.
No local Lean execution or external axiom audit has been performed. -/

open Finset
namespace KTheta.HighHarmonicRegular
noncomputable section

/-- If a positive index is below twice p and is not p, then it is a p-unit. -/
theorem not_dvd_of_lt_twice (p j : ℕ) (hp : 0 < p) (hj : 0 < j)
    (hjt : j < 2*p) (hne : j ≠ p) : ¬ p ∣ j := by
  intro hd
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := by
    by_contra h
    have hkz : k = 0 := by omega
    simp [hkz] at hk
    omega
  have hk2 : k < 2 := by
    by_contra h
    have hm := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
    nlinarith [hk]
  have hk1 : k = 1 := by omega
  apply hne
  simpa [hk1] using hk

/-- The sum obtained by removing the p-index is p-integral below 2p. -/
theorem regular_harmonic_integral (p a : ℕ) [Fact p.Prime]
    (ha : a < 2*p) :
    Apery.VG p (∑ j ∈ (Icc 1 a).erase p, 1/(j : ℚ)^5) 0 := by
  apply Apery.VG.sum
  intro j hj
  have hj' := Finset.mem_erase.mp hj
  have hj'' := Finset.mem_Icc.mp hj'.2
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hnd : ¬ p ∣ j := not_dvd_of_lt_twice p j hp (by omega) (by omega) hj'.1
  have hval : padicValRat p (j : ℚ) = 0 := by
    have hzero : padicValNat p j = 0 :=
      padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hnd))
    simp only [padicValRat.of_nat, hzero, Nat.cast_zero]
  have hvalQ : (padicValRat p (j : ℚ) : ℚ) ≤ 0 := by simp [hval]
  have hne : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have hinv : Apery.VG p ((j : ℚ)⁻¹) 0 := by
    simpa using Apery.VG.inv (p := p) hne hvalQ
  simpa only [one_div, inv_pow, mul_zero] using hinv.pow 5

/-- In the range p ≤ a < 2p the exceptional summand is explicit. -/
theorem harmonic_regular_part_integral (p a : ℕ) [Fact p.Prime]
    (hpa : p ≤ a) (ha : a < 2*p) :
    Apery.VG p (Apery.H5 a - 1/(p : ℚ)^5) 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp : p ∈ Icc 1 a := Finset.mem_Icc.mpr ⟨hp1, hpa⟩
  have hsum := Finset.sum_erase_add (Icc 1 a) (fun j : ℕ => 1/(j : ℚ)^5) hp
  have heq : Apery.H5 a - 1/(p : ℚ)^5 =
      ∑ j ∈ (Icc 1 a).erase p, 1/(j : ℚ)^5 := by
    unfold Apery.H5
    linarith
  rw [heq]
  exact regular_harmonic_integral p a ha

end
end KTheta.HighHarmonicRegular
