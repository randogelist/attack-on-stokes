import RieszRoute

set_option maxHeartbeats 6000000

noncomputable section
namespace NativeClassEuler

open Complex Filter Finset MeasureTheory Set GRHReorg.SignedLandau
open ArithmeticFunction.vonMangoldt
open scoped BigOperators Topology Asymptotics LSeries.notation

/-- The concrete mod predicate in the v2 sum agrees with Mathlib's residue-class weights. -/
theorem classPsi_eq_residueSum (M : ℕ) (x : ℝ) :
    classPsi M x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass (1 : ZMod M) k := by
  classical
  unfold classPsi
  apply Finset.sum_congr rfl
  intro n _
  have hn : (n : ZMod M) = 1 ↔ n % M = 1 % M := by
    simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff' n 1 M
  simp [residueClass, Set.indicator_apply, hn]

theorem classPsi_nonneg (M : ℕ) (x : ℝ) : 0 ≤ classPsi M x := by
  rw [classPsi_eq_residueSum]
  exact Finset.sum_nonneg (fun k _ => residueClass_nonneg _ k)

theorem classPsi_monotone (M : ℕ) : Monotone (classPsi M) := by
  intro x y h
  rw [classPsi_eq_residueSum, classPsi_eq_residueSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor h))
    (fun k _ _ => residueClass_nonneg _ k)

theorem classPsi_measurable (M : ℕ) : Measurable (classPsi M) :=
  (classPsi_monotone M).measurable

theorem classPsi_le_linear (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    classPsi M x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [classPsi_eq_residueSum, Chebyshev.psi_eq_sum_Icc]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k :=
      Finset.sum_le_sum (fun k _ => residueClass_le (1 : ZMod M) k)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc (by omega) le_rfl) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

end NativeClassEuler
end

#print axioms NativeClassEuler.classPsi_eq_residueSum
