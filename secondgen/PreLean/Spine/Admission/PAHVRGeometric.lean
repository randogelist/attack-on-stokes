import PreLean.Spine.Admission.PAtoms
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum

/-!
# A linear shift on geometric GP rows

Multiplying the support integer by a translates the logarithm by log a.
The binomial expansion therefore uses only lower logarithmic orders with
the same first coordinate.
-/

noncomputable section

namespace Secondgen.Admission

def JetClosed (J : Finset Index) : Prop :=
  ∀ i ∈ J, ∀ m : ℕ, m ≤ i.2 → (i.1, m) ∈ J

def gpPowerRow (J : Finset Index) (a j : ℕ) (i : J) : ℝ :=
  GP.feature i.val.1 i.val.2 (a ^ (j + 1) - 1)

private theorem feature_at_power {a : ℕ} (ha : 1 < a) (j k m : ℕ) :
    GP.feature k m (a ^ (j + 1) - 1) =
      (-Real.log ((a : ℝ) ^ (j + 1))) ^ m / (((a : ℝ) ^ (j + 1)) ^ (2 * k)) := by
  have hp : 1 ≤ a ^ (j + 1) := one_le_pow₀ ha.le
  have hcast : ((a ^ (j + 1) - 1 : ℕ) : ℝ) + 1 = (a : ℝ) ^ (j + 1) := by
    rw [Nat.cast_sub hp, Nat.cast_one, sub_add_cancel, Nat.cast_pow]
  rw [GP.feature, hcast]

private def lowerJet {J : Finset Index} (hc : JetClosed J) (i : J) (m : ℕ) : J :=
  ⟨(i.val.1, min m i.val.2), hc i.val i.property _ (min_le_right _ _)⟩

private def powerCoeff (a : ℕ) (i : Index) (m : ℕ) : ℝ :=
  (-Real.log (a : ℝ)) ^ (i.2 - m) * (i.2.choose m : ℝ) / ((a : ℝ) ^ (2 * i.1))

private def powerStep {J : Finset Index} (hc : JetClosed J) (a : ℕ) :
    (J → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun v i := ∑ m ∈ Finset.range (i.val.2 + 1), v (lowerJet hc i m) * powerCoeff a i m
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- The same linear map advances every row along the geometric progression. -/
theorem gpPowerRow_step (J : Finset Index) (hc : JetClosed J) (a : ℕ) (ha : 1 < a) :
    ∃ A : (J → ℝ) →ₗ[ℝ] (J → ℝ), ∀ j : ℕ, gpPowerRow J a (j + 1) = A (gpPowerRow J a j) := by
  refine ⟨powerStep hc a, fun j => ?_⟩
  funext i
  have ha0 : 0 < a := lt_trans Nat.zero_lt_one ha
  change GP.feature i.val.1 i.val.2 (a ^ (j + 1 + 1) - 1) =
    ∑ m ∈ Finset.range (i.val.2 + 1), gpPowerRow J a j (lowerJet hc i m) * powerCoeff a i m
  rw [feature_at_power ha (j + 1), pow_succ (a : ℝ) (j + 1),
    Real.log_mul (by positivity) (by positivity), neg_add, add_pow, mul_pow, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hle : m ≤ i.val.2 := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  simp only [gpPowerRow, lowerJet, min_eq_left hle, feature_at_power ha, powerCoeff]
  rw [div_mul_div_comm, mul_assoc]

end Secondgen.Admission
