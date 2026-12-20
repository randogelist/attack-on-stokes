import Mathlib

/-! A continuous periodization by integer translates descends to the product
of unit circles. Reindexing the total sum requires no summability assumption. -/

namespace FrontierPrime.Expanded
open Topology
set_option autoImplicit false

private theorem torus_same_fiber {d : Type} (f : (d → ℝ) → ℂ) {x y : d → ℝ}
    (h : ∀ i, (x i : UnitAddCircle) = (y i : UnitAddCircle)) :
    (∑' n : d → ℤ, f (x + fun i => (n i : ℝ))) =
      ∑' n : d → ℤ, f (y + fun i => (n i : ℝ)) := by
  have hdiff (i : d) : ∃ k : ℤ, (k : ℝ) = x i - y i := by
    have hz : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, h i, sub_self]
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  choose k hk using hdiff
  let g := fun n : d → ℤ => f (y + fun i => (n i : ℝ))
  refine Eq.trans ?_ ((Equiv.addLeft k).tsum_eq g)
  refine tsum_congr fun n => ?_
  change f (x + fun i => (n i : ℝ)) = f (y + fun i => ((k i + n i : ℤ) : ℝ))
  apply congrArg f
  funext i
  change x i + (n i : ℝ) = y i + ((k i + n i : ℤ) : ℝ)
  rw [Int.cast_add, hk i]
  ring

theorem torus_lift {d : Type} [Fintype d] (f : (d → ℝ) → ℂ)
    (hc : Continuous (fun x : d → ℝ => ∑' n : d → ℤ, f (x + fun i => (n i : ℝ)))) :
    ∃ F : C(UnitAddTorus d, ℂ), ∀ x : d → ℝ,
      F (fun i => (x i : UnitAddCircle)) = ∑' n : d → ℤ, f (x + fun i => (n i : ℝ)) := by
  let q : (d → ℝ) → UnitAddTorus d := fun x i => (x i : UnitAddCircle)
  have hcircle : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) :=
    QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap (A := fun _ : d => ℝ) (B := fun _ : d => UnitAddCircle)
      (f := fun _ => ((↑) : ℝ → UnitAddCircle)) (fun _ => hcircle)
  obtain ⟨pick, hpick⟩ := hq.surjective.hasRightInverse
  let g := fun x : d → ℝ => ∑' n : d → ℤ, f (x + fun i => (n i : ℝ))
  have he : (g ∘ pick) ∘ q = g := by
    funext x
    exact torus_same_fiber f (x := pick (q x)) (y := x)
      (fun i => congrFun (hpick (q x)) i)
  have hcont : Continuous (g ∘ pick) := by
    apply hq.continuous_comp_iff.mp
    rw [he]
    exact hc
  exact ⟨⟨g ∘ pick, hcont⟩, fun x => congrFun he x⟩

end FrontierPrime.Expanded
