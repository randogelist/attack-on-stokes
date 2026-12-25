import BUGEAUD_DURAND.LiteratureNearCritical
import BUGEAUD_DURAND.PrimeLowerMerge

/-! Merge the near-critical literature range with the independently
verified prime-window Part B receiver. The remaining arithmetic
statement is restricted to the true middle interval and remains OPEN.
No literature CX is declared as a kernel axiom. -/
namespace BugeaudDurand.LiteraturePrimeMiddle

open scoped ENNReal
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.LiteratureNearCritical BugeaudDurand.PrimeWindowStage
open BugeaudDurand.PrimeLowerMerge BugeaudDurand.LowerMerge
open BugeaudDurand.IntrinsicMeasure

noncomputable section

/-- Single sufficient prime arithmetic property, only on the middle
interval not supplied by the literature or intrinsic branch. -/
def MiddlePrimeWindowArithmetic (ε : ℝ) : Prop :=
  ∀ t u : ℝ, 2+ε ≤ t → t < criticalExponent →
    0 < u → u < δ+2/t-1 →
      ∃ v K₀ C : ℝ, u < v ∧ 0 ≤ K₀ ∧ 0 ≤ C ∧
        CofinalFrozenPrime t u v K₀ C

theorem BD_middle_external_from_prime_window
    (ε : ℝ) (A : MiddlePrimeWindowArithmetic ε)
    (t : ℝ) (ht : 2 < t) (hlo : 2+ε ≤ t) (hhi : t < criticalExponent) :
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
  obtain ⟨v,K₀,C,hv,hK,hC,hwindow⟩ := A t u hlo hhi hu0 hu
  exact BugeaudDurand.PrimeArithmeticSchedule.BD_lower_from_cofinal_occupancy
    (BD_cofinal_occupancy_from_frozen_prime hwindow hu0 hv hK hC)
    s hs hs1 hsu ht0 (BD_windowEnergyConstant_nonneg hu0 hv hK hC)

/-- Exact Part B receiver, with the He–Liao literature conclusion on
its actual near-critical range and one remaining prime-window estimate. -/
theorem BD_PART_B_FROM_HELIAO_AND_PRIME_MIDDLE
    (ε : ℝ) (L : HeLiaoNearCritical ε) (A : MiddlePrimeWindowArithmetic ε) :
    ∀ t : ℝ, 2 < t → predictedDim t ≤ dimH (approximationSet t) := by
  intro t ht
  by_cases hc : criticalExponent ≤ t
  · exact BD_partB_large_t t ht hc
  by_cases hn : t < 2+ε
  · exact BD_partB_near_critical ε L t ht hn
  · have hhi : t < criticalExponent := lt_of_not_ge hc
    unfold predictedDim
    rw [max_eq_right ((BD_external_dominates_iff t (by linarith)).mpr hhi).le]
    exact BD_middle_external_from_prime_window ε A t ht (le_of_not_gt hn) hhi

/-- A nonempty gap remains unless the literature range reaches the
intrinsic transition. This makes the range limitation explicit. -/
theorem BD_middle_window_vacuous {ε : ℝ} (h : criticalExponent ≤ 2+ε) :
    MiddlePrimeWindowArithmetic ε := by
  intro t u hlo hhi hu hu'
  exact False.elim ((not_lt_of_ge (h.trans hlo)) hhi)

/-- If a literature range actually reaches the transition, Part B is
closed from that literature proposition alone. The paper does NOT
supply this range comparison, so it remains an explicit premise. -/
theorem BD_PART_B_IF_LITERATURE_REACHES_TRANSITION
    (ε : ℝ) (L : HeLiaoNearCritical ε) (h : criticalExponent ≤ 2+ε) :
    ∀ t : ℝ, 2 < t → predictedDim t ≤ dimH (approximationSet t) :=
  BD_PART_B_FROM_HELIAO_AND_PRIME_MIDDLE ε L (BD_middle_window_vacuous h)

#print axioms BD_middle_external_from_prime_window
#print axioms BD_PART_B_FROM_HELIAO_AND_PRIME_MIDDLE
#print axioms BD_middle_window_vacuous
#print axioms BD_PART_B_IF_LITERATURE_REACHES_TRANSITION

end
end BugeaudDurand.LiteraturePrimeMiddle
