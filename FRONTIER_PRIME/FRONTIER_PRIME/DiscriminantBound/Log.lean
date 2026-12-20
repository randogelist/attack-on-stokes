import FRONTIER_PRIME.DiscriminantBound.Absolute
import FRONTIER_PRIME.DiscriminantBound.Rank

/-! The sharper degree-sensitive estimate and the uniform constant 2. -/

namespace FrontierPrime.DB
open ES
set_option autoImplicit false

private theorem discr_pos_real (m n : ℕ) :
    (0 : ℝ) < |(NumberField.discr (KField m n) : ℝ)| := by
  apply abs_pos.mpr
  exact_mod_cast NumberField.discr_ne_zero (KField m n)

theorem log_discr_degree {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    logDiscK m n ≤ (degreeK m n : ℝ) * Real.log (4 * (degreeK m n : ℝ)) := by
  have he := Real.log_le_log (discr_pos_real m n) (absolute_discr hm hn)
  rw [Real.log_pow] at he
  exact he

private theorem scale_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    4 * (degreeK m n : ℝ) ≤ (2 * (m : ℝ) * (n : ℝ)) ^ 2 := by
  have hd : (degreeK m n : ℝ) ≤ (m : ℝ) * ((m : ℝ) * n) := by
    exact_mod_cast degree_le hm hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ 4 * ((m : ℝ) * ((m : ℝ) * n)) :=
      mul_le_mul_of_nonneg_left hd (by norm_num)
    _ ≤ 4 * ((m : ℝ) * ((m : ℝ) * n)) * (n : ℝ) :=
      le_mul_of_one_le_right (by positivity) h1
    _ = _ := by ring

theorem log_discr_uniform {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    logDiscK m n ≤ 2 * (degreeK m n : ℝ) * Real.log (2 * (m : ℝ) * (n : ℝ)) := by
  have he := Real.log_le_log (discr_pos_real m n) ((absolute_discr hm hn).trans
    (pow_le_pow_left₀ (by positivity) (scale_le hm hn) (degreeK m n)))
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at he
  exact he.trans_eq (by ring)

end FrontierPrime.DB
