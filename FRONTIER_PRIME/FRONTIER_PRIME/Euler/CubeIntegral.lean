import Mathlib

/-! The half-open cube and its integer translates partition the whole space.
Applying the partition to the norm justifies summation under the integral. -/

namespace FrontierPrime.Expanded
open MeasureTheory Set Filter
set_option autoImplicit false

private theorem cube_cells {d E : Type} [Fintype d] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : (d → ℝ) → E) (hf : Integrable f) :
    HasSum (fun n : d → ℤ =>
      ∫ x in {x : d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1}, f (x + fun i => (n i : ℝ)))
      (∫ x, f x) := by
  classical
  let C := {x : d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1}
  let v : (d → ℤ) → d → ℝ := fun n i => (n i : ℝ)
  let T : (d → ℤ) → Set (d → ℝ) := fun n => (fun x => x - v n) ⁻¹' C
  have hC : MeasurableSet C := by
    have he : C = ⋂ i : d, {x : d → ℝ | x i ∈ Ioc (0 : ℝ) 1} := by
      ext x
      simp only [C, mem_setOf_eq, mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)
  have hT (n : d → ℤ) : MeasurableSet (T n) :=
    hC.preimage (show Measurable (fun x : d → ℝ => x - v n) from
      measurable_id.sub measurable_const)
  have hmem (x : d → ℝ) (n : d → ℤ) :
      x ∈ T n ↔ ∀ i, ⌈x i⌉ = n i + 1 := by
    change (∀ i, x i - (n i : ℝ) ∈ Ioc (0 : ℝ) 1) ↔ _
    apply forall_congr'
    intro i
    rw [mem_Ioc, Int.ceil_eq_iff, Int.cast_add, Int.cast_one, add_sub_cancel_right,
      sub_pos, sub_le_iff_le_add, add_comm (1 : ℝ)]
  have hd : Pairwise fun n m => Disjoint (T n) (T m) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun x hx hy => hnm ?_
    funext i
    exact add_right_cancel (((hmem x n).mp hx i).symm.trans ((hmem x m).mp hy i))
  have hu : (⋃ n, T n) = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨fun i => ⌈x i⌉ - 1, (hmem _ _).mpr ?_⟩
    exact fun i => (sub_add_cancel ⌈x i⌉ 1).symm
  have htranslate (n : d → ℤ) :
      (∫ x in T n, f x) = ∫ x in C, f (x + v n) := by
    rw [← integral_indicator (hT n), ← integral_indicator hC,
      ← integral_add_right_eq_self ((T n).indicator f) (v n)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have ht : x + v n ∈ T n ↔ x ∈ C := by
      change x + v n - v n ∈ C ↔ x ∈ C
      rw [add_sub_cancel_right]
    dsimp only
    by_cases hx : x ∈ C
    · rw [indicator_of_mem (ht.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt ht.mp hx), indicator_of_notMem hx]
  have h := hasSum_integral_iUnion hT hd hf.integrableOn
  rw [hu, setIntegral_univ] at h
  simp_rw [htranslate] at h
  exact h

theorem cube_integral {d : Type} [Fintype d] (f : (d → ℝ) → ℂ) (hf : Integrable f) :
    (∫ x, f x) = ∫ x in {x : d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      ∑' n : d → ℤ, f (x + fun i => (n i : ℝ)) := by
  classical
  refine (cube_cells f hf).tsum_eq.symm.trans ?_
  exact integral_tsum_of_summable_integral_norm
    (μ := volume.restrict {x : d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1})
    (F := fun (n : d → ℤ) (x : d → ℝ) => f (x + fun i => (n i : ℝ)))
    (fun n => (hf.comp_add_right (fun i => (n i : ℝ))).integrableOn)
    (cube_cells (fun x => ‖f x‖) hf.norm).summable

end FrontierPrime.Expanded
