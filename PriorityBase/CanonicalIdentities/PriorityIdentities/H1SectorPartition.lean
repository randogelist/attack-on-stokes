import PriorityIdentities.FiniteAxisOrder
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

/-- Compare magnitudes in decreasing order, then compare axis indices in increasing order. -/
private def axisLE (x : Fin d → ℝ) (i j : Fin d) : Bool :=
  decide (|x j| < |x i| ∨ |x j| = |x i| ∧ i ≤ j)

private theorem axisLE_iff (x : Fin d → ℝ) (i j : Fin d) :
    axisLE x i j ↔ |x j| < |x i| ∨ |x j| = |x i| ∧ i ≤ j :=
  decide_eq_true_iff

private theorem axisLE_trans (x : Fin d → ℝ) (i j k : Fin d)
    (hij : axisLE x i j) (hjk : axisLE x j k) : axisLE x i k := by
  apply (axisLE_iff _ _ _).mpr
  rcases (axisLE_iff _ _ _).mp hij with hij | ⟨hij, ij⟩ <;>
    rcases (axisLE_iff _ _ _).mp hjk with hjk | ⟨hjk, jk⟩
  · exact Or.inl (hjk.trans hij)
  · exact Or.inl (hjk.trans_lt hij)
  · exact Or.inl (hjk.trans_eq hij)
  · exact Or.inr ⟨hjk.trans hij, ij.trans jk⟩

private theorem axisLE_total (x : Fin d → ℝ) (i j : Fin d) :
    axisLE x i j || axisLE x j i := by
  rw [Bool.or_eq_true, axisLE_iff, axisLE_iff]
  rcases lt_trichotomy |x i| |x j| with h | h | h
  · exact Or.inr (Or.inl h)
  · exact (le_total i j).imp (fun hij => Or.inr ⟨h.symm, hij⟩) (fun hji => Or.inr ⟨h, hji⟩)
  · exact Or.inl (Or.inl h)

private theorem axisLE_antisymm (x : Fin d → ℝ) (i j : Fin d)
    (hij : axisLE x i j) (hji : axisLE x j i) : i = j := by
  rcases (axisLE_iff _ _ _).mp hij with a | ⟨a, ij⟩ <;>
    rcases (axisLE_iff _ _ _).mp hji with b | ⟨b, ji⟩
  · exact (a.asymm b).elim
  · exact (a.ne b.symm).elim
  · exact (b.ne a.symm).elim
  · exact le_antisymm ij ji

/-- The list of axes in decreasing magnitude order, with stable index ties. -/
def sectorIndex (x : Fin d → ℝ) : Equiv.Perm (Fin d) where
  toFun := FiniteAxisOrder.axisAt (axisLE x)
  invFun := FiniteAxisOrder.rank (axisLE x)
  left_inv := FiniteAxisOrder.rank_axisAt _
  right_inv := FiniteAxisOrder.axisAt_rank _

theorem sectorIndex_eq_iff (x : Fin d → ℝ) (π : Equiv.Perm (Fin d)) :
    sectorIndex x = π ↔ ∀ i j, i < j →
      (|x (π j)| < |x (π i)| ∨ (|x (π j)| = |x (π i)| ∧ π i < π j)) := by
  constructor
  · rintro rfl i j hij
    have h := FiniteAxisOrder.ordered _ (axisLE_trans x) (axisLE_total x) hij
    rcases (axisLE_iff x _ _).mp h with h | ⟨h, hle⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, lt_of_le_of_ne hle ((sectorIndex x).injective.ne hij.ne)⟩
  · intro h
    have sorted (i j : Fin d) (hij : i < j) : axisLE x (π i) (π j) :=
      (axisLE_iff _ _ _).mpr ((h i j hij).imp_right fun h => ⟨h.1, h.2.le⟩)
    have same := FiniteAxisOrder.unique _ (axisLE_trans x) (axisLE_total x) (axisLE_antisymm x)
      π (fun {_ _} he => π.injective he) π.surjective sorted
    exact Equiv.ext (congrFun same)

@[simp] theorem sectorIndex_neg (x : Fin d → ℝ) : sectorIndex (-x) = sectorIndex x := by
  apply (sectorIndex_eq_iff _ _).mpr
  simpa only [Pi.neg_apply, abs_neg] using (sectorIndex_eq_iff x _).mp rfl

@[simp] theorem sectorIndex_zero : sectorIndex (0 : Fin d → ℝ) = Equiv.refl _ := by
  apply (sectorIndex_eq_iff _ _).mpr
  intro i j hij
  exact Or.inr ⟨rfl, hij⟩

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
