import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05CircleGrowth
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# WX-05. The full formula on the common index set of complex points

Using the actual analytic orders, extend each sum by zero to ℂ.
This lets finite product identities compare different strip families.
The unrestricted sum also gives convergence along every growing radius.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

def evaluation (j : ℕ) : ℂ := shift (oddAnchor j : ℂ)

def fullAt (f : ℂ → ℂ) (j : ℕ) : ℝ := (logDeriv f (evaluation j)).re

def orderWeight (f : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℝ :=
  (analyticOrderNatAt f z : ℝ) * ((oddAnchor j - (point z).1) /
    ((oddAnchor j - (point z).1)^2 + (point z).2^2))

structure FullFormula (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  away : ∀ j, f (evaluation j) ≠ 0
  sums : ∀ j, HasSum (orderWeight f j) (fullAt f j)

namespace Completion

variable {H : StripLFamily} {m : H.Object} (C : Completion H m)

theorem disk_atTop : Tendsto C.disk atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro r t h s hs
    exact (C.mem_disk t s).mpr (((C.mem_disk r s).mp hs).trans h)
  · intro s
    exact ⟨dist s.val ((1 : ℂ)/2), (C.mem_disk _ s).mpr le_rfl⟩

theorem all_radii (h : C.DiskLimit) (j : ℕ) :
    Tendsto (fun r => ∑ s ∈ C.disk r, fullTerm H m j s) atTop (𝓝 (C.full j)) := by
  have hh : Tendsto (fun S : Finset (Mark H m) => ∑ s ∈ S, fullTerm H m j s)
      atTop (𝓝 (C.full j)) :=
    (exhausts_iff (fullTerm_nonneg H m j)).mp (C.exhausts h j)
  exact hh.comp C.disk_atTop

theorem order_sum_iff (j : ℕ) :
    HasSum (orderWeight C.J j) (fullAt C.J j) ↔ HasSum (fullTerm H m j) (C.full j) := by
  let S := {z : ℂ | H.marked.nontrivialZero m z}
  have hs : Function.support (orderWeight C.J j) ⊆ S := by
    intro z hz
    change orderWeight C.J j z ≠ 0 at hz
    apply (C.zero_iff z).mp
    apply apply_eq_zero_of_analyticOrderNatAt_ne_zero
    intro h
    exact hz (by rw [orderWeight, h, Nat.cast_zero, zero_mul])
  have he : (orderWeight C.J j ∘ (Subtype.val : Mark H m → ℂ)) = fullTerm H m j := by
    funext s
    rw [Function.comp_apply, orderWeight, C.identify.order s, fullTerm]
  rw [← hasSum_subtype_iff_of_support_subset hs]
  change HasSum (orderWeight C.J j ∘ (Subtype.val : Mark H m → ℂ)) (C.full j) ↔ _
  rw [he]

theorem formula_iff : FullFormula C.J ↔ C.DiskLimit := by
  constructor
  · intro h j
    have hh : Tendsto (fun S : Finset (Mark H m) => ∑ s ∈ S, fullTerm H m j s)
        atTop (𝓝 (C.full j)) := (C.order_sum_iff j).mp (h.sums j)
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact ⟨fun n => n, ht, (hh.comp C.disk_atTop).comp ht⟩
  · intro h
    refine ⟨C.diff, C.anchor_ne_zero, fun j => (C.order_sum_iff j).mpr ?_⟩
    exact (exhausts_iff (fullTerm_nonneg H m j)).mp (C.exhausts h j)

theorem formula_of_growth (h : C.CircleGrowth) : FullFormula C.J :=
  C.formula_iff.mpr (C.diskLimit_of_growth h)

end Completion

end Secondgen.Admission.OddURH.WX05

end
