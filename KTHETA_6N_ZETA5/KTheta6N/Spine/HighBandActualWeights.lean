import KTheta6N.Spine.HighProtectedGeneral

/-!
Actual pole-weight estimates for the first high-prime band and the zero
class of the third band. These results do not prove the band determinant
budget or the global high-coefficient endpoint.
-/

open Finset Polynomial
open scoped BigOperators
namespace KTheta.HighBandActualWeights
noncomputable section

/-- Every actual retained pole has affine weight depth at least -1 above
the pole range, with no protection condition. -/
theorem above_poles_weight_depth (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) (ha : a ∈ Family.poles n) :
    Apery.GV p (HighRankOne.poleWeight n a) (-1) := by
  have ha' := Finset.mem_Icc.mp ha
  have hden := HighPairs.residueDen_tail_le_one n p a hn hp ha
  have hres := HighProtectedGeneral.residue_depth_of_denominator n p a 1 hden
  norm_num at hres
  have hval := CustomHigh.lowPole_integral n p a hn (by omega) (by omega) (by omega)
  have h := Apery.GV.C_mul hres hval
  norm_num at h
  simpa only [HighRankOne.poleWeight] using h

/-- In the same band, the actual protected reflected pole has residue
depth at least three. Membership is retained explicitly. -/
theorem above_poles_protected_residue (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p)
    (ha : p-s ∈ Family.poles n) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    Apery.VG p (Family.residue n (p-s)) 3 := by
  have hs : s ≤ p := by omega
  have hcollision : (p : ℤ) ∣ (s : ℤ)^2 - ((p-s : ℕ) : ℤ)^2 := by
    refine ⟨2*(s : ℤ) - (p : ℤ), ?_⟩
    rw [Nat.cast_sub hs]
    ring
  have hden := HighPairs.residueDen_tail_le_one n p (p-s) hn hp ha
  have h := HighProtectedGeneral.residue_depth_of_collision_and_denominator
    n p (p-s) s 1 hs1 hsn hcollision hden
  norm_num at h
  exact h

/-- The protected reflected pole weight itself inherits the three-unit
gain, since its affine factor is integral below p. -/
theorem above_poles_protected_weight (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p)
    (ha : p-s ∈ Family.poles n) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    Apery.GV p (HighRankOne.poleWeight n (p-s)) 3 := by
  have ha' := Finset.mem_Icc.mp ha
  have hres := above_poles_protected_residue n p s hn hp ha hs1 hsn
  have hval := CustomHigh.lowPole_integral n p (p-s) hn (by omega)
    (by omega) (by omega)
  have h := Apery.GV.C_mul hres hval
  norm_num at h
  simpa only [HighRankOne.poleWeight] using h

/-- In the third high-prime band the actual pole p has no other retained
node colliding with it, so its denominator valuation is exactly zero. -/
theorem third_zero_denominator (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n) :
    padicValRat p (Middle.residueDen n p) = 0 := by
  classical
  have hp : 4*n < p := by omega
  have hpole : p ∈ Family.poles n := by
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  rw [HighCollisionArithmetic.residueDen_depth_above_four n p p hn hp hpole]
  apply Finset.sum_eq_zero
  intro b hb
  have hb' := Finset.mem_Icc.mp (Finset.mem_erase.mp hb).2
  have hne := (Finset.mem_erase.mp hb).1
  split_ifs <;> omega

/-- The full actual zero-class pole weight has depth at least -1, exactly
the exceptional unit included in the established third-band raw budget. -/
theorem third_zero_weight_depth (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n) :
    Apery.GV p (HighRankOne.poleWeight n p) (-1) := by
  have hpole : p ∈ Family.poles n := by
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  have hden : padicValRat p (Middle.residueDen n p) ≤ (0 : ℤ) := by
    simpa only [third_zero_denominator n p hn h16 h8] using (le_refl (0 : ℤ))
  have h := HighProtectedGeneral.zero_class_weight_depth_of_denominator
    n p p 0 hn (by omega) hpole (dvd_refl p) hden
  norm_num at h
  exact h

/-- Every retained index in the zero class is the explicit index p in this
band, making the exceptional estimate applicable to the actual class. -/
theorem third_zero_class_index (n p a : ℕ) (hn : 2 ≤ n)
    (h16 : 16*n < 3*p) (ha : a ∈ Family.poles n) (hdiv : p ∣ a) :
    a = p := by
  have ha' := Finset.mem_Icc.mp ha
  have hp0 : 0 < p := by omega
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : 0 < k := by
    by_contra hz
    have hkz : k = 0 := by omega
    simp [hkz] at hk
    omega
  have hk2 : k < 2 := by
    by_contra hz
    have hh := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
    nlinarith [hk]
  have hk1 : k = 1 := by omega
  simpa [hk1] using hk

end
end KTheta.HighBandActualWeights
