import CollatzDeltaOne.Positive.Prefix.Spine.Fixed

/-!
Normalize the r7 comparison before specializing Q and L. The test uses L
symbolically. Neither the numerator raised to Q nor 4^(Q*L) occurs in it.
The real inequality selects the thresholds. Each orbit test uses integers.
-/
namespace CollatzDeltaOne.Positive.Prefix
set_option autoImplicit false

private theorem log_ratio (c : ℝ) (q l e : ℕ) (hc : 0 < c) (hl : l = 3^e) :
    Real.log (c * (((2 * (l:ℝ))^q) / (4:ℝ)^(q*l))) =
      Real.log c + (((q:ℝ) * Real.log 2 + ((q*e : ℕ) : ℝ) * Real.log 3)
        - ((q*2 : ℕ) : ℝ) * (l:ℝ) * Real.log 2) := by
  have h2 : (0:ℝ) < 2 := zero_lt_two
  have h4 : (0:ℝ) < 4 := by norm_num
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr (by rw [hl]; exact Nat.pow_pos (by decide))
  have ht := pow_pos (mul_pos h2 hl') q
  have hu := pow_pos h4 (q*l)
  have he : Real.log (l:ℝ) = (e:ℝ) * Real.log 3 := by
    rw [hl, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hf : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul h2.ne' h2.ne', two_mul]
  rw [Real.log_mul hc.ne' (div_pos ht hu).ne', Real.log_div ht.ne' hu.ne',
    Real.log_pow, Real.log_pow, Real.log_mul h2.ne' hl'.ne', he, hf]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_add (q:ℝ) (Real.log 2), ← mul_assoc (q:ℝ) (e:ℝ),
    ← mul_assoc ((q:ℝ) * l) 2, mul_assoc (q:ℝ) (l:ℝ) 2,
    mul_comm (l:ℝ) 2, ← mul_assoc (q:ℝ) 2]

noncomputable def logFloor : ℝ :=
  Real.log (99 / (2000 * Real.log (4/3))) +
    ((((1099511627776 : ℕ) : ℝ) * Real.log 2 +
      ((18889465931478580854784 : ℕ) : ℝ) * Real.log 3)
      - ((2199023255552 : ℕ) : ℝ) * (L:ℝ) * Real.log 2)

theorem log_lower : Real.log lower = logFloor := by
  have hc : (0:ℝ) < 99 / (2000 * Real.log (4/3)) :=
    div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have h₁ : Q * (2^34) = 18889465931478580854784 := by unfold Q; decide
  have h₂ : Q * 2 = 2199023255552 := by unfold Q; decide
  have h₃ : Q = 1099511627776 := by unfold Q; decide
  rw [lower_formula, log_ratio _ Q L (2^34) hc rfl, h₁, h₂, h₃]
  <;> rfl

private theorem log_test_iff (p k : ℕ) (hp : 0 < p) :
    (p:ℝ) / ((2^k : ℕ) : ℝ) < lower ↔
      Real.log (p:ℝ) - (k:ℝ) * Real.log 2 < logFloor := by
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hk : (0:ℝ) < ((2^k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  rw [← Real.log_lt_log_iff (div_pos hp' hk) lower_pos, log_lower,
    Real.log_div hp'.ne' hk.ne', Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

def ScaledTests : Prop :=
  ∀ p k : ℕ, 0 < p → Real.log (p:ℝ) - (k:ℝ) * Real.log 2 < logFloor →
    Reduced p k

theorem explicit_iff_scaled :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ ScaledTests := by
  rw [explicit_iff_reduced]
  constructor
  · intro h p k hp hs
    exact h p k ((log_test_iff p k hp).mpr hs)
  · intro h p k hs
    rcases Nat.eq_zero_or_pos p with he | hp
    · subst p
      intro N
      refine ⟨N,le_rfl,0,(reducedAt_iff 0 k N 0).mpr ?_⟩
      rw [Nat.zero_mul]
      exact Nat.zero_le _
    · exact h p k hp ((log_test_iff p k hp).mp hs)

#print axioms CollatzDeltaOne.Positive.Prefix.log_lower
#print axioms CollatzDeltaOne.Positive.Prefix.explicit_iff_scaled

end CollatzDeltaOne.Positive.Prefix
