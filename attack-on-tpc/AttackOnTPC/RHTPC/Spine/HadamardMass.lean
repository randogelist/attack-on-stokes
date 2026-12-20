import AttackOnTPC.RHTPC.Spine.IntegratedZeros
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical part of the Hadamard mass

The sum over zeros is a separate analytic identity. We bound its target
using the decreasing sequence H_n - log(n + 1/2), so only H_10 needs
to be evaluated.
-/
set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def HadamardMassIdentity : Prop :=
  HasSum (fun ρ : ZetaZeroOccurrence => (ρ.z * (1 - ρ.z))⁻¹)
    ((2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) : ℝ) : ℂ)

private theorem half_step (x : ℝ) (hx : 0 ≤ x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1 + 1/2) - Real.log (x + 1/2) := by
  have hp : 0 < 2 * (x+1) := by linarith
  have hu : 1 / (2 * (x + 1)) < 1 := (div_lt_iff₀ hp).2 (by linarith)
  have he := Real.sum_range_le_log_div (by positivity) hu 1
  rw [Finset.sum_range_one] at he
  have hr : (1 + 1 / (2 * (x + 1))) / (1 - 1 / (2 * (x + 1))) =
      (x + 1 + 1/2) / (x + 1/2) := by
    have hsub := sub_pos.mpr hu
    apply (div_eq_div_iff hsub.ne' (by positivity)).2
    field_simp
    ring
  rw [hr, Real.log_div (by positivity) (by positivity)] at he
  norm_num at he
  rw [show (x + 1)⁻¹ = 2 * (1 / (2 * (x+1))) by field_simp]
  linarith only [he]

private def halfH (n : ℕ) : ℝ := harmonic n - Real.log ((n : ℝ) + 1/2)

private theorem halfH_anti : Antitone halfH := by
  apply antitone_nat_of_succ_le
  intro n
  unfold halfH
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_one, Nat.cast_succ]
  linarith only [half_step (n : ℝ) (Nat.cast_nonneg _)]

private theorem gamma_upper : Real.eulerMascheroniConstant <
    7381/2520 - Real.log (21/2) + 1/2000 := by
  have he : halfH 10 = 7381/2520 - Real.log (21/2) := by
    unfold halfH
    norm_num
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1000
  rw [Real.eulerMascheroniSeq', if_neg (by decide : (1000:ℕ) ≠ 0)] at h
  have hl := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < (((1000 : ℕ) : ℝ) + 1/2) / ((1000 : ℕ) : ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hl
  have hs := halfH_anti (by decide : 10 ≤ (1000:ℕ))
  rw [he] at hs
  unfold halfH at hs
  linarith only [h, hs, hl]

private theorem log_42pi_lower : (488:ℝ)/100 < Real.log (42 * Real.pi) := by
  have h2 := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num) 4
  rw [show (1 + 1/3) / (1 - 1/3) = (2:ℝ) by norm_num] at h2
  norm_num [Finset.sum_range_succ] at h2
  have hp : (0:ℝ) < 42 * Real.pi := by positivity
  have hq : (2:ℝ)^7 / (42 * Real.pi) < 971/1000 :=
    (div_lt_iff₀ hp).2 (by linarith only [Real.pi_gt_d2])
  have hl := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 2^7 / (42 * Real.pi) by positivity)
  rw [Real.log_div (by positivity) hp.ne', Real.log_pow, Nat.cast_ofNat] at hl
  linarith only [hl, hq, h2]

theorem hadamard_mass_lt :
    2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) < 1 / 20 := by
  have hl := log_42pi_lower
  rw [show 42 * Real.pi = 21/2 * (4 * Real.pi) by ring,
    Real.log_mul (by norm_num) (by positivity)] at hl
  linarith only [hl, gamma_upper]

theorem zeroMassBound_of_hadamard (hm : HadamardMassIdentity) : ZeroMassBound :=
  ⟨_, hadamard_mass_lt.le, hm⟩

theorem integratedEstimate_of_hadamard
    (hf : IntegratedExplicitFormula) (hm : HadamardMassIdentity) : IntegratedEstimate :=
  integratedEstimate_of_zeros hf (zeroMassBound_of_hadamard hm)

end AttackOnTPC.RHTPC
