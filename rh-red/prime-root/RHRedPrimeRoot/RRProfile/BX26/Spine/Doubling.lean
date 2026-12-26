import RHRedPrimeRoot.RRProfile.BX26.Spine.Envelope

/-! R05 BX26. Pass from the integer test at squares to a bound at doubled indices. -/

set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX26

private theorem log_four_upper : Real.log 4 ≤ 3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  linarith

private theorem logV_split_at (a b : ℕ) (hab : a ≤ b) :
    logV b = logV a +
      ∑ m ∈ Finset.range (b - a), Chebyshev.psi ((a + m : ℕ) : ℝ) := by
  rw [logV_eq_psi b, logV_eq_psi a]
  have h := Finset.sum_range_add (fun m : ℕ => Chebyshev.psi m) a (b - a)
  rw [Nat.add_sub_of_le hab] at h
  exact h

theorem logV_le_of_le (a b : ℕ) (hab : a ≤ b) : logV a ≤ logV b := by
  rw [logV_split_at a b hab]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Chebyshev.psi_nonneg _)

/-- The extra interval has at most 4j terms and each costs at most 28j². -/
theorem short_gap (a b j : ℕ) (hab : a ≤ b)
    (hgap : b ≤ a + 4 * j) (htop : b ≤ 4 * j ^ 2) :
    logV b ≤ logV a + 112 * (j : ℝ) ^ 3 := by
  rw [logV_split_at a b hab]
  refine add_le_add le_rfl ?_
  have hlen : b - a ≤ 4 * j := by omega
  have hlen' : ((b - a : ℕ) : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast hlen
  calc
    _ ≤ ∑ _m ∈ Finset.range (b - a), 28 * (j : ℝ) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro m hm
      have hm' := Finset.mem_range.mp hm
      have hindex : a + m ≤ 4 * j ^ 2 := by omega
      have hreal : ((a + m : ℕ) : ℝ) ≤ 4 * (j : ℝ) ^ 2 := by exact_mod_cast hindex
      have hnonneg : 0 ≤ ((a + m : ℕ) : ℝ) := Nat.cast_nonneg _
      calc
        _ ≤ (Real.log 4 + 4) * ((a + m : ℕ) : ℝ) :=
          Chebyshev.psi_le_const_mul_self hnonneg
        _ ≤ 7 * ((a + m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [log_four_upper]) hnonneg
        _ ≤ 7 * (4 * (j : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hreal (by norm_num)
        _ = _ := by ring
    _ = ((b - a : ℕ) : ℝ) * (28 * (j : ℝ) ^ 2) := by simp
    _ ≤ (4 * (j : ℝ)) * (28 * (j : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hlen' (by positivity)
    _ = _ := by ring

private theorem twice_square (h : IntegerTest 4) (j : ℕ) (hj : 2 ≤ j) :
    logV (2 * j ^ 2) ≤ 4 * logV (j ^ 2) + 3 * (j : ℝ) ^ 3 := by
  have htest := (log_test_iff 4 j (by decide)).mp (h j hj)
  have hc := mul_le_mul_of_nonneg_left log_four_upper (pow_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) 3)
  rw [Nat.cast_ofNat] at htest
  linarith only [htest, hc]

/-- A one-sided bound, with any given cubic coefficient, on all squares. -/
def Cubic (D : ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → logV (2 * j ^ 2) ≤ 4 * logV (j ^ 2) + D * (j : ℝ)^3

/-- K is the coefficient that the lower estimate will lose after descent. -/
def DoubleBound (K : ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → logV ((2 * j)^2) ≤ 16 * logV (j^2) + 8*K * (j : ℝ)^3

/-- Interpolate at the first square past 2j², then use the bound again. -/
theorem double_of_cubic {D K : ℝ} (hd : 0 ≤ D) (hc : Cubic D)
    (hk' : 448 + 12 * D ≤ 8 * K) : DoubleBound K := by
  intro j hj
  let k := Nat.sqrt (2 * j ^ 2) + 1
  have hlow : 2 * j ^ 2 ≤ k ^ 2 := (Nat.lt_succ_sqrt' (2 * j ^ 2)).le
  have hleft : j ≤ Nat.sqrt (2 * j ^ 2) := Nat.le_sqrt'.mpr (by omega)
  have hright : Nat.sqrt (2 * j ^ 2) < 2 * j := by
    refine Nat.sqrt_lt'.mpr ?_
    have hpos : 0 < j ^ 2 := pow_pos (by omega : 0 < j) 2
    nlinarith only [hpos]
  have hk : 2 ≤ k := by dsimp only [k]; omega
  have hkj : k ≤ 2 * j := Nat.succ_le_of_lt hright
  have hgap : k ^ 2 ≤ 2 * j ^ 2 + 4 * j := by
    dsimp only [k] at hkj ⊢
    nlinarith only [Nat.sqrt_le' (2 * j ^ 2), hkj]
  have htop : k ^ 2 ≤ 4 * j ^ 2 := by
    have hp := Nat.pow_le_pow_left hkj 2
    nlinarith only [hp]
  have hlast : (2 * j) ^ 2 ≤ 2 * k ^ 2 := by nlinarith only [hlow]
  have hreal : (k : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hkj
  have hcube : (k : ℝ) ^ 3 ≤ 8 * (j : ℝ) ^ 3 := by
    calc
      _ ≤ (2 * (j : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hreal 3
      _ = _ := by ring
  have h₁ := logV_le_of_le _ _ hlast
  have h₂ := hc k hk
  have h₃ := short_gap _ _ j hlow hgap htop
  have h₄ := hc j hj
  have h₅ : 0 ≤ (j : ℝ) ^ 3 := by positivity
  linarith only [h₁, h₂, h₃, h₄, mul_le_mul_of_nonneg_left hcube hd,
    mul_le_mul_of_nonneg_right hk' h₅]

theorem doubling (h : IntegerTest 4) (j : ℕ) (hj : 2 ≤ j) :
    logV ((2 * j) ^ 2) ≤ 16 * logV (j ^ 2) + 600 * (j : ℝ) ^ 3 := by
  have hd := double_of_cubic (D := 3) (K := 75) (by norm_num)
    (twice_square h) (by norm_num) j hj
  norm_num at hd
  exact hd

end RHRedPrimeRoot.RRProfile.BX26
