import HLChan.Spine.ChanDischarge

/-!
The power test and the normalized moment estimate have the same uniformity
in the dyadic width. The denominator includes the full scale of the moment.
-/

set_option autoImplicit false

namespace MasterPackage.HardyLittlewood.Composite194

def IsDyadic (B : ℕ) : Prop := ∃ i : ℕ, B = 2 ^ i

def IntegerBound (N D : ℕ → ℕ → ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 2 ≤ t →
    ∀ B : ℕ, 1 ≤ B → B ≤ t ^ 2 → IsDyadic B →
      N t B ^ j ≤ t ^ 2 * D t B ^ j

def RealBound (N D : ℕ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 2 ≤ t →
    ∀ B : ℕ, 1 ≤ B → B ≤ t ^ 2 → IsDyadic B →
      (N t B : ℝ) / (D t B : ℝ) ≤ C * ((t : ℝ) ^ 2) ^ ε

private theorem ratio_pow_iff (n d t j : ℕ) (hd : 0 < d) :
    n ^ j ≤ t ^ 2 * d ^ j ↔ ((n : ℝ) / (d : ℝ)) ^ j ≤ (t : ℝ) ^ 2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [div_pow, div_le_iff₀ (pow_pos hd' j)]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- In the forward implication one may take the constant to be one.
For the converse, use exponent 1/(2j) and increase the threshold past C^j. -/
theorem integerBound_iff (N D : ℕ → ℕ → ℕ)
    (hD : ∀ t B : ℕ, 2 ≤ t → 1 ≤ B → 0 < D t B) :
    IntegerBound N D ↔ RealBound N D := by
  constructor
  · intro h ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt ε⁻¹
    have hjr : 0 < (j : ℝ) := lt_trans (inv_pos.mpr hε) hj
    have hjn : 0 < j := by exact_mod_cast hjr
    have hsmall : (j : ℝ)⁻¹ ≤ ε := by
      calc
        (j : ℝ)⁻¹ ≤ (ε⁻¹)⁻¹ := (inv_le_inv₀ hjr (inv_pos.mpr hε)).mpr hj.le
        _ = ε := inv_inv ε
    obtain ⟨t₀, hpow⟩ := h j hjn
    refine ⟨1, zero_lt_one, t₀, ?_⟩
    intro t ht₀ ht B hB hBt hdy
    have hp := (ratio_pow_iff (N t B) (D t B) t j (hD t B ht hB)).mp
      (hpow t ht₀ ht B hB hBt hdy)
    have hq : 0 ≤ (N t B : ℝ) / (D t B : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have ht₁ : 1 ≤ (t : ℝ) := by
      exact_mod_cast (show 1 ≤ t from le_trans (by decide : 1 ≤ 2) ht)
    have ht₂ : 1 ≤ (t : ℝ) ^ 2 := one_le_pow₀ ht₁
    rw [one_mul]
    calc
      (N t B : ℝ) / (D t B : ℝ)
          = (((N t B : ℝ) / (D t B : ℝ)) ^ j) ^ ((j : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast hq hjn.ne').symm
      _ ≤ ((t : ℝ) ^ 2) ^ ((j : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hq j) hp (inv_nonneg.mpr hjr.le)
      _ ≤ ((t : ℝ) ^ 2) ^ ε := Real.rpow_le_rpow_of_exponent_le ht₂ hsmall
  · intro h j hj
    have hjn : 0 < j := hj
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hjn
    obtain ⟨C, _, t₀, hreal⟩ := h ((j : ℝ)⁻¹ / 2) (half_pos (inv_pos.mpr hjr))
    obtain ⟨u, hu⟩ := exists_nat_gt (C ^ j)
    refine ⟨max t₀ u, ?_⟩
    intro t ht₀ ht B hB hBt hdy
    have hu' : u ≤ t := (le_max_right t₀ u).trans ht₀
    have hC : C ^ j ≤ (t : ℝ) := hu.le.trans (by exact_mod_cast hu')
    have hq : 0 ≤ (N t B : ℝ) / (D t B : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hle := hreal t ((le_max_left t₀ u).trans ht₀) ht B hB hBt hdy
    apply (ratio_pow_iff (N t B) (D t B) t j (hD t B ht hB)).mpr
    calc
      ((N t B : ℝ) / (D t B : ℝ)) ^ j
          ≤ (C * ((t : ℝ) ^ 2) ^ ((j : ℝ)⁻¹ / 2)) ^ j :=
            pow_le_pow_left₀ hq hle j
      _ = C ^ j * (t : ℝ) := by
        rw [mul_pow, Real.rpow_div_two_eq_sqrt _ (sq_nonneg _),
            Real.sqrt_sq (Nat.cast_nonneg t),
            Real.rpow_inv_natCast_pow (Nat.cast_nonneg t) hjn.ne']
      _ ≤ (t : ℝ) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg t)

end MasterPackage.HardyLittlewood.Composite194
