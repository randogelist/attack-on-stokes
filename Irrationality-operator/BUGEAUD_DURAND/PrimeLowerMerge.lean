import BUGEAUD_DURAND.PrimeWindowStage
import BUGEAUD_DURAND.LowerMergePrelean

/-! Exact Part B receiver from a single cofinal frozen prime-window
property. It neither asserts the arithmetic property nor submits a
solution to the public Bugeaud–Durand problem. -/
namespace BugeaudDurand.PrimeLowerMerge

open scoped ENNReal NNReal
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.PrimeWindowStage
open BugeaudDurand.IntrinsicMeasure BugeaudDurand.LowerMerge

noncomputable section

/-- The remaining sufficient prime arithmetic object for Part B.
A stage requires two-sided counts of the same frozen prime window,
uniform in all parent cylinders and cofinal in depth and shell. -/
def PrimeWindowArithmetic : Prop :=
  ∀ t u : ℝ, 2 < t → δ/t < δ+2/t-1 → 0 < u → u < δ+2/t-1 →
    ∃ v K₀ C : ℝ, u < v ∧ 0 ≤ K₀ ∧ 0 ≤ C ∧ CofinalFrozenPrime t u v K₀ C

theorem BD_windowEnergyConstant_nonneg {u v K₀ C : ℝ}
    (hu : 0 < u) (hv : u < v) (hK : 0 ≤ K₀) (hC : 0 ≤ C) :
    0 ≤ windowEnergyConstant u v K₀ C := by
  have he1 : (3:ℝ)^(u-v) < 1 := by
    rw [← Real.rpow_zero (3:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have he2 : (3:ℝ)^(-u) < 1 := by
    rw [← Real.rpow_zero (3:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  unfold windowEnergyConstant
  exact add_nonneg (div_nonneg hC (by linarith))
    (div_nonneg (by positivity) (by linarith))

theorem BD_external_dim_lower_from_prime_window
    (A : PrimeWindowArithmetic) (t : ℝ) (ht : 2 < t)
    (hdom : δ/t < δ+2/t-1) :
    ENNReal.ofReal (δ+2/t-1) ≤ dimH (approximationSet t) := by
  apply BD_ofReal_le_of_intermediate
  intro s hs hsb
  let u := (s+(δ+2/t-1))/2
  have hsu : s < u := by dsimp [u]; linarith
  have hu : u < δ+2/t-1 := by dsimp [u]; linarith
  have hu0 := hs.trans hsu
  have ht0 : 0 < t := by linarith
  have h2 : (2:ℝ)/t < 1 := (div_lt_iff₀ ht0).mpr (by linarith)
  have hδ := BD_delta_pos_lt_one
  have hs1 : s ≤ 1 := by linarith
  obtain ⟨v,K₀,C,hv,hK,hC,hwindow⟩ := A t u ht hdom hu0 hu
  exact BugeaudDurand.PrimeArithmeticSchedule.BD_lower_from_cofinal_occupancy
    (BD_cofinal_occupancy_from_frozen_prime hwindow hu0 hv hK hC)
    s hs hs1 hsu ht0 (BD_windowEnergyConstant_nonneg hu0 hv hK hC)

theorem BD_PART_B_FROM_PRIME_WINDOW (A : PrimeWindowArithmetic)
    (t : ℝ) (ht : 2 < t) :
    predictedDim t ≤ dimH (approximationSet t) := by
  unfold predictedDim
  by_cases h : δ/t < δ+2/t-1
  · rw [max_eq_right h.le]
    exact BD_external_dim_lower_from_prime_window A t ht h
  · rw [max_eq_left (le_of_not_gt h)]
    exact BD_intrinsic_dim_lower t (by linarith)

#print axioms BD_windowEnergyConstant_nonneg
#print axioms BD_external_dim_lower_from_prime_window
#print axioms BD_PART_B_FROM_PRIME_WINDOW

end
end BugeaudDurand.PrimeLowerMerge
