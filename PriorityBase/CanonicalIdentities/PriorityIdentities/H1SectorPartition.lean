import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Frequency sectors in arbitrary dimension

The sector label lists every axis in decreasing order of coordinate magnitude.
The smaller index comes first at ties. Thus the labels in dimension three are
the six orders 012, 021, 102, 120, 201 and 210 of the registered partition.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace PriorityIdentities.H1SectorPartition

variable {d : ℕ}

/-- The list of axes in decreasing magnitude order, with stable index ties. -/
def sectorIndex (x : Fin d → ℝ) : Equiv.Perm (Fin d) :=
  Tuple.sort (fun j => -|x j|)

theorem sectorIndex_eq_iff (x : Fin d → ℝ) (π : Equiv.Perm (Fin d)) :
    sectorIndex x = π ↔ ∀ i j, i < j →
      (|x (π j)| < |x (π i)| ∨ (|x (π j)| = |x (π i)| ∧ π i < π j)) := by
  rw [eq_comm, sectorIndex, Tuple.eq_sort_iff]
  constructor
  · rintro ⟨hm, ht⟩ i j hij
    have h : -|x (π i)| ≤ -|x (π j)| := hm hij.le
    rcases (neg_le_neg_iff.mp h).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, ht i j hij (congrArg Neg.neg heq.symm)⟩
  · intro h
    constructor
    · apply monotone_iff_forall_lt.mpr
      intro i j hij
      rcases h i j hij with hlt | ⟨heq, _⟩
      · exact neg_le_neg hlt.le
      · exact neg_le_neg heq.le
    · intro i j hij heq
      rcases h i j hij with hlt | ⟨_, ht⟩
      · exact (hlt.ne (neg_inj.mp heq).symm).elim
      · exact ht

@[simp] theorem sectorIndex_neg (x : Fin d → ℝ) : sectorIndex (-x) = sectorIndex x := by
  simp [sectorIndex]

@[simp] theorem sectorIndex_zero : sectorIndex (0 : Fin d → ℝ) = Equiv.refl _ := by
  apply Tuple.sort_eq_refl_iff_monotone.mpr
  intro i j hij
  simp

/-- Borel measurability on Euclidean space and measurability on the lattice
follow from the same finite collection of coordinate comparisons. -/
theorem measurableSet_sector {X : Type*} [MeasurableSpace X] {coords : X → Fin d → ℝ}
    (h : ∀ j, Measurable (fun x => coords x j)) (π : Equiv.Perm (Fin d)) :
    MeasurableSet {x | sectorIndex (coords x) = π} := by
  simp only [sectorIndex_eq_iff, ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun (_ : i < j) => ?_
  have hlt := measurableSet_lt (continuous_abs.measurable.comp (h (π j))) (continuous_abs.measurable.comp (h (π i)))
  have heq := measurableSet_eq_fun (continuous_abs.measurable.comp (h (π j))) (continuous_abs.measurable.comp (h (π i)))
  by_cases ht : π i < π j
  · simpa only [ht, and_true, ofPred_or, Function.comp_apply] using hlt.union heq
  · simpa only [ht, and_false, or_false, Function.comp_apply] using hlt

/-- Integrating an energy density over every sector counts each frequency once. -/
theorem sum_sector_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {coords : X → Fin d → ℝ} (h : ∀ j, Measurable (fun x => coords x j))
    {energy : X → ℝ} (he : Integrable energy μ) :
    (∑ π : Equiv.Perm (Fin d), ∫ x in {x | sectorIndex (coords x) = π}, energy x ∂μ) =
      ∫ x, energy x ∂μ := by
  classical
  simp_rw [← integral_indicator (measurableSet_sector h _)]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    simp [Set.indicator_apply, eq_comm (a := sectorIndex (coords x))]
  · intro π _
    exact he.indicator (measurableSet_sector h π)

section L2

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]

/-- Squared L² norm as the integral of the squared pointwise norm. -/
theorem norm_sq_eq_integral (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable f),
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg (fun _ => sq_nonneg _)

/-- Pythagoras for actual L² classes agreeing with the sector restrictions a.e.
The measure can be Lebesgue measure or counting measure. -/
theorem sum_norm_sector_sq_of_ae {coords : X → Fin d → ℝ}
    (h : ∀ j, Measurable (fun x => coords x j)) (f : Lp E 2 μ)
    (pieces : Equiv.Perm (Fin d) → Lp E 2 μ)
    (hp : ∀ π, (pieces π : X → E) =ᵐ[μ] {x | sectorIndex (coords x) = π}.indicator f) :
    (∑ π, ‖pieces π‖ ^ 2) = ‖f‖ ^ 2 := by
  have he := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [norm_sq_eq_integral f, ← sum_sector_integral h he]
  apply Finset.sum_congr rfl
  intro π _
  rw [norm_sq_eq_integral, ← integral_indicator (measurableSet_sector h π)]
  apply integral_congr_ae
  filter_upwards [hp π] with x hx
  by_cases hm : sectorIndex (coords x) = π <;> simp [hx, hm]

end L2

end PriorityIdentities.H1SectorPartition
