import KTheta6N.Spine.KThetaHighBandArithmetic

/-!
Finite size reductions for the first two high-prime bands.
No local Lean run or external axiom audit has been performed.
These facts do not prove a determinant valuation bound.
-/
namespace KTheta.HighCornerArithmetic
noncomputable section

/-- A retained pole divisible by p in the high range can only be p or 2p. -/
theorem zero_class_poles (n p a : ℕ) (hn : 2 ≤ n) (hp : 3*n < p)
    (ha : a ∈ Family.poles n) (hdiv : p ∣ a) :
    a = p ∨ a = 2*p := by
  have ha' := Finset.mem_Icc.mp ha
  have hp0 : 0 < p := by omega
  have hlt : a < 3*p := by omega
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : 0 < k := by
    by_contra h
    have hkz : k = 0 := by omega
    simp only [hkz, mul_zero] at hk
    omega
  have hk3 : k < 3 := by
    by_contra h
    have hm := Nat.mul_le_mul_left p (show 3 ≤ k by omega)
    nlinarith [hk]
  have hcases : k = 1 ∨ k = 2 := by omega
  rcases hcases with h | h
  · left
    subst k
    simpa using hk
  · right
    subst k
    simpa [Nat.mul_comm] using hk

/-- The polynomial corner size never exceeds the number of matrix rows in
this prime range. -/
theorem corner_le_row_count (n p : ℕ) (hp : 3*n < p) :
    Normalization.Profile.highCorner n p ≤ (6*n : ℤ) := by
  unfold Normalization.Profile.highCorner
  change max 0 (9*(n:ℤ) - 2*(p:ℤ) + 2) ≤ 6*(n:ℤ)
  have hpZ : (3:ℤ)*(n:ℤ) < (p:ℤ) := by exact_mod_cast hp
  have hnZ : (0:ℤ) ≤ (n:ℤ) := by positivity
  rw [max_le_iff]
  constructor <;> omega

/-- When the corner expression is nonpositive, there are no corner rows. -/
theorem corner_zero (n p : ℕ) (h : 9*n+2 ≤ 2*p) :
    Normalization.Profile.highCorner n p = 0 := by
  unfold Normalization.Profile.highCorner
  apply max_eq_left
  push_cast
  simp only [Int.ofNat_eq_natCast]
  omega

/-- In the active corner the frozen integer expression needs no truncation. -/
theorem corner_active (n p : ℕ) (h : 2*p ≤ 9*n+2) :
    Normalization.Profile.highCorner n p =
      9*(n:ℤ) - 2*(p:ℤ) + 2 := by
  unfold Normalization.Profile.highCorner
  apply max_eq_right
  push_cast
  simp only [Int.ofNat_eq_natCast]
  omega

end
end KTheta.HighCornerArithmetic
