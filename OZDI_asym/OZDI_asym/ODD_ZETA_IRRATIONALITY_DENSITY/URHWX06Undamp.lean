import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# WX-06. Recover a half-power bound by summation by parts

The endpoint and the total variation of the inverse weight are charged
against the same bound on all partial sums up to X. Each factor uses
half the available exponent ε.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

def HalfBound (E : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
    |E X| ≤ C * ((X : ℝ) + 1) ^ ((1 : ℝ)/2 + ε)

def Variation (k : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
    |k X| + (∑ m ∈ Finset.range X, |k (m+1) - k m|) ≤
      C * ((X : ℝ) + 1) ^ ((1 : ℝ)/2 + ε)

variable {E u k : ℕ → ℝ}

/-- The first variation term vanishes since the prefix of length zero is empty. -/
theorem undamp_identity (h0 : E 0 = 0)
    (hid : ∀ n : ℕ, E (n+1) - E n = k (n+1) * u (n+1)) (X : ℕ) :
    E X = k X * prefixSum u X -
      ∑ m ∈ Finset.range X, (k (m+1) - k m) * prefixSum u m := by
  induction X with
  | zero => simp [h0, prefixSum]
  | succ X ih =>
    have hp : prefixSum u (X+1) = prefixSum u X + u (X+1) := by
      unfold prefixSum
      rw [Finset.sum_range_succ]
    rw [sub_eq_iff_eq_add.mp (hid X), ih, Finset.sum_range_succ, hp]
    ring

theorem undamp_estimate (h0 : E 0 = 0)
    (hid : ∀ n : ℕ, E (n+1) - E n = k (n+1) * u (n+1))
    (X : ℕ) {M : ℝ} (hM : ∀ m ≤ X, |prefixSum u m| ≤ M) :
    |E X| ≤ (|k X| + ∑ m ∈ Finset.range X, |k (m+1) - k m|) * M := by
  rw [undamp_identity h0 hid X, sub_eq_add_neg, add_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM X le_rfl) (abs_nonneg _)
  · rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro m hm
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM m (Finset.mem_range.mp hm).le) (abs_nonneg _)

theorem halfBound_of_inverse (h0 : E 0 = 0) (hA : Small (prefixSum u))
    (hid : ∀ n : ℕ, E (n+1) - E n = k (n+1) * u (n+1))
    (hvar : Variation k) : HalfBound E := by
  intro ε hε
  obtain ⟨A, hA0, hsum⟩ := hA (ε/2) (half_pos hε)
  obtain ⟨K, hK0, hk⟩ := hvar (ε/2) (half_pos hε)
  refine ⟨K * A, mul_nonneg hK0 hA0, fun X => ?_⟩
  have hx : 0 < (X : ℝ) + 1 := by positivity
  let M := A * ((X : ℝ) + 1) ^ (ε/2)
  have hM0 : 0 ≤ M := mul_nonneg hA0 (Real.rpow_nonneg hx.le _)
  have hM (m : ℕ) (hm : m ≤ X) : |prefixSum u m| ≤ M := by
    have hle : (m : ℝ) + 1 ≤ (X : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hm) le_rfl
    exact (hsum m).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle (half_pos hε).le) hA0)
  refine (undamp_estimate h0 hid X hM).trans ?_
  refine (mul_le_mul_of_nonneg_right (hk X) hM0).trans_eq ?_
  unfold M
  rw [show (1 : ℝ)/2 + ε = (1/2 + ε/2) + ε/2 by ring,
    Real.rpow_add hx (1/2 + ε/2) (ε/2)]
  ring

#print axioms undamp_identity
#print axioms undamp_estimate
#print axioms halfBound_of_inverse

end Secondgen.Admission.OddURH.WX06

end
