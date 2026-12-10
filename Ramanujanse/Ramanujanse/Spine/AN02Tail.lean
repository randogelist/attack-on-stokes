import Ramanujanse.Spine.AnalyticalTerminal
import MethbokeAddon.EhrenfestObstruction.PhysicalReferenceTail
import SingularClosure.FourierSobolevOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-!
AN02 AC02: exact high-pass Sobolev multiplier, with arbitrary integer
gain. For the work target we choose H5 reference control, hence a
four-derivative gain in H1. This strengthens the indexed H3 route
and permits H4 convergence for the physical pointwise readout.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set MeasureTheory SingularClosure
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open scoped BigOperators ContDiff

namespace Ramanujanse
noncomputable section

def an02HighPass (N : ℕ) (k : Frequency) : ℂ :=
  if k ∈ sobolevCutoffModes N then 0 else 1

theorem AN02_HIGH_PASS_BOUND (s d N : ℕ) (hN : 0 < N) (k : Frequency) :
    torusSobolevWeight k ^ s * ‖an02HighPass N k‖ ≤
      ((N : ℝ)⁻¹) ^ d * torusSobolevWeight k ^ (s + d) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hInv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNr.le
  have hw : 0 ≤ torusSobolevWeight k := (torusSobolevWeight_pos k).le
  by_cases hk : k ∈ sobolevCutoffModes N
  · simp only [an02HighPass, if_pos hk, norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg hInv _) (pow_nonneg hw _)
  · have hbase : 1 ≤ (N : ℝ)⁻¹ * torusSobolevWeight k := by
      calc
        1 = (N : ℝ)⁻¹ * (N : ℝ) := (inv_mul_cancel₀ hNr.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (torusSobolevWeight_ge_cutoff hk) hInv
    have hpower : 1 ≤ ((N : ℝ)⁻¹ * torusSobolevWeight k) ^ d := by
      simpa only [one_pow] using
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hbase d)
    simp only [an02HighPass, if_neg hk, norm_one, mul_one]
    calc
      torusSobolevWeight k ^ s = 1 * torusSobolevWeight k ^ s := (one_mul _).symm
      _ ≤ ((N : ℝ)⁻¹ * torusSobolevWeight k) ^ d * torusSobolevWeight k ^ s :=
        mul_le_mul_of_nonneg_right hpower (pow_nonneg hw _)
      _ = _ := by rw [mul_pow, pow_add]; ring

def an02Tail (s d N : ℕ) (hN : 0 < N)
    (c : TorusSobolev (s + d)) : TorusSobolev s :=
  torusSobolevMultiplierLinear s (s + d) (an02HighPass N)
    (((N : ℝ)⁻¹) ^ d) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) d)
    (AN02_HIGH_PASS_BOUND s d N hN) c

theorem AN02_TAIL_NORM (s d N : ℕ) (hN : 0 < N)
    (c : TorusSobolev (s + d)) :
    ‖an02Tail s d N hN c‖ ≤ ((N : ℝ)⁻¹) ^ d * ‖c‖ :=
  torusSobolevMultiplierLinear_norm_le s (s + d) (an02HighPass N)
    (((N : ℝ)⁻¹) ^ d) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) d)
    (AN02_HIGH_PASS_BOUND s d N hN) c

theorem AN02_TAIL_COEFF (s d N : ℕ) (hN : 0 < N)
    (c : TorusSobolev (s + d)) (hz : ∀ i : Fin 3, c.val 0 i = 0) :
    (an02Tail s d N hN c).val = c.val - cutoffCoeff N c.val := by
  unfold an02Tail
  rw [torusSobolevMultiplierLinear_coeff]
  funext k i
  change an02HighPass N k * c.val k i = c.val k i - cutoffCoeff N c.val k i
  by_cases hk : k ∈ cutoffModes N
  · have hm : k ∈ sobolevCutoffModes N := Finset.mem_insert_of_mem hk
    rw [an02HighPass, if_pos hm, cutoffCoeff_apply_of_mem _ hk i] <;> ring
  · by_cases hzero : k = 0
    · subst k
      rw [hz i, cutoffCoeff_apply_of_not_mem _ hk i] <;> ring
    · have hm : k ∉ sobolevCutoffModes N := by
        simp only [sobolevCutoffModes, Finset.mem_insert, not_or]
        exact ⟨hzero, hk⟩
      rw [an02HighPass, if_neg hm, cutoffCoeff_apply_of_not_mem _ hk i] <;> ring

theorem AN02_REFERENCE_H1_TAIL_H5
    (ν S : ℝ) (a : Field) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a u p)
    (T : ℝ) (hTS : T < S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n t (ht : t ∈ Icc (0 : ℝ) T),
      (∫ x in unitCube, ‖physicalReferenceTail (n + 1) (u t) x‖ ^ 2) +
        physicalDissipation (physicalReferenceTail (n + 1) (u t)) ≤
          12 * ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 4 * K) ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := initial_front_uniform_sobolev_norm ν S a u p H 5 T hTS
  refine ⟨K, hK, ?_⟩
  intro n t ht
  have htime : t ∈ Ico (0 : ℝ) S := ⟨ht.1, ht.2.trans_lt hTS⟩
  have hs := initial_front_smooth_slices ν S a u p H t htime
  let c : TorusSobolev 5 := initialFrontSobolev 5 ν S a u p H t htime
  let r : TorusSobolev 1 := an02Tail 1 4 (n + 1) (Nat.succ_pos n) c
  have hcoeff : r.val = datumFourierCoeff (physicalReferenceTail (n + 1) (u t)) := by
    change (an02Tail 1 4 (n + 1) (Nat.succ_pos n) c).val = _
    rw [AN02_TAIL_COEFF 1 4 (n + 1) (Nat.succ_pos n) c
      (initialFrontSobolev_meanZero 5 ν S a u p H t htime)]
    change datumFourierCoeff (u t) - cutoffCoeff (n + 1) (datumFourierCoeff (u t)) = _
    exact (physicalReferenceTail_coeff (n + 1) (u t) hs.smooth.continuous).symm
  have hphysical := smooth_periodic_physical_H1_le_torusSobolev
    (physicalReferenceTail (n + 1) (u t))
    (physicalReferenceTail_smooth (n + 1) (u t) hs.smooth)
    (physicalReferenceTail_periodic (n + 1) (u t) hs.periodic) r hcoeff
  have hr : ‖r‖ ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ 4 * K :=
    (AN02_TAIL_NORM 1 4 (n + 1) (Nat.succ_pos n) c).trans
      (mul_le_mul_of_nonneg_left (hbound t ht) (by positivity))
  exact hphysical.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by norm_num))

end
end Ramanujanse
