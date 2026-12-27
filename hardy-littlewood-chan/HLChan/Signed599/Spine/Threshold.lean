import HLChan.Signed599.Spine.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The integer test for the one-sided real power threshold. -/

set_option autoImplicit false
noncomputable section
open Filter

namespace MasterPackage.HardyLittlewood.Signed599

/-- Negative numerators pass automatically, including at X = 0. -/
def Pass (i X : ℕ) (q : ℚ) : Prop :=
  q.num.toNat ^ (i + 1) ≤ q.den ^ (i + 1) * X

def nu (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

theorem nu_pos (i : ℕ) : 0 < nu i := by
  unfold nu
  positivity

theorem eventually_nu {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i : ℕ in Filter.atTop, nu i ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  filter_upwards [eventually_ge_atTop N] with i hi
  have hNi : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  rw [nu, one_div]
  calc
    ((i : ℝ) + 1)⁻¹ ≤ (ε⁻¹)⁻¹ :=
      (inv_le_inv₀ (by positivity : 0 < (i : ℝ) + 1) (inv_pos.mpr hε)).mpr
        (hN.le.trans (hNi.trans (le_add_of_nonneg_right zero_le_one)))
    _ = ε := inv_inv ε

private theorem threshold_ratio (n d i X : ℕ) (hd : 0 < d) :
    n ^ (i + 1) ≤ d ^ (i + 1) * X ↔
      (n : ℝ) / (d : ℝ) ≤ (X : ℝ) ^ nu i := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq : 0 ≤ (n : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg n) hd'.le
  have hj : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have he : nu i = (((i + 1 : ℕ) : ℝ)⁻¹) := by
    rw [nu, one_div, Nat.cast_add, Nat.cast_one]
  have hpow : n ^ (i + 1) ≤ d ^ (i + 1) * X ↔
      ((n : ℝ) / (d : ℝ)) ^ (i + 1) ≤ (X : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hd' (i + 1)), Nat.mul_comm (d ^ (i + 1)) X]
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  rw [hpow, he]
  constructor
  · intro h
    calc
      (n : ℝ) / (d : ℝ) =
          (((n : ℝ) / (d : ℝ)) ^ (i + 1)) ^ (((i + 1 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hq hj).symm
      _ ≤ (X : ℝ) ^ (((i + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hq _) h (inv_nonneg.mpr (Nat.cast_nonneg _))
  · intro h
    exact (pow_le_pow_left₀ hq h (i + 1)).trans_eq
      (Real.rpow_inv_natCast_pow (Nat.cast_nonneg X) hj)

theorem pass_iff (i X : ℕ) (q : ℚ) :
    Pass i X q ↔ (q : ℝ) ≤ (X : ℝ) ^ nu i := by
  rw [Pass, threshold_ratio q.num.toNat q.den i X q.den_pos, Rat.cast_def]
  by_cases hz : 0 ≤ q.num
  · have hc : (q.num.toNat : ℝ) = (q.num : ℝ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hz)
    rw [hc]
  · have hz' : q.num ≤ 0 := (lt_of_not_ge hz).le
    have hn : (q.num : ℝ) ≤ 0 := by exact_mod_cast hz'
    have hzero : q.num.toNat = 0 := by omega
    have hx : 0 ≤ (X : ℝ) ^ nu i := Real.rpow_nonneg (Nat.cast_nonneg X) _
    constructor
    · intro _
      exact (div_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg q.den)).trans hx
    · intro _
      rw [hzero, Nat.cast_zero, zero_div]
      exact hx

end MasterPackage.HardyLittlewood.Signed599
end
