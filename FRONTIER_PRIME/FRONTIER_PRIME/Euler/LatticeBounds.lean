import Mathlib

/-! A coordinate-free estimate avoids expanding Euclidean coordinate
instances inside the proof of lattice summability. -/
namespace FrontierPrime.Expanded
open Filter
set_option autoImplicit false

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : Type} [Fintype d]

private theorem lattice_image_bounds {ι : Type} (b : Module.Basis d ℝ E) (v : ι → E)
    (hv : Function.Injective v) (hL : ∀ i, v i ∈ Submodule.span ℤ (Set.range b)) :
    (∀ R : ℝ, Set.Finite {i | ‖v i‖ ≤ R}) ∧
      ∀ r : ℝ, r < -(Module.finrank ℝ E : ℝ) → Summable (fun i => ‖v i‖ ^ r) := by
  let L := Submodule.span ℤ (Set.range b)
  constructor
  · intro R
    have hf := ZSpan.setFinite_inter b
      (Metric.isBounded_closedBall (x := (0 : E)) (r := R))
    refine (hf.preimage_embedding ⟨v, hv⟩).subset (fun i hi => ⟨?_,hL i⟩)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hi
  · intro r hr
    let j : ι → L := fun i => ⟨v i, hL i⟩
    have hj : Function.Injective j := fun _ _ h => hv (congrArg Subtype.val h)
    have he : Module.finrank ℤ L = Module.finrank ℝ E := ZLattice.rank ℝ L
    rw [← he] at hr
    exact (ZLattice.summable_norm_rpow L r hr).comp_injective hj

theorem integer_image_bounds (A : (d → ℝ) ≃L[ℝ] E) :
    (∀ R : ℝ, Set.Finite {n : d → ℤ | ‖A (fun i => (n i : ℝ))‖ ≤ R}) ∧
    ∀ r : ℝ, r < -(Fintype.card d : ℝ) →
      Summable (fun n : d → ℤ => ‖A (fun i => (n i : ℝ))‖ ^ r) := by
  classical
  let b := (Pi.basisFun ℝ d).map A.toLinearEquiv
  let L := Submodule.span ℤ (Set.range b)
  let v : (d → ℤ) → E := fun n => A (fun i => (n i : ℝ))
  have hv : Function.Injective v := by
    intro n m h
    have he : (fun i => (n i : ℝ)) = (fun i => (m i : ℝ)) := A.injective h
    funext i
    exact_mod_cast congrFun he i
  have hL (n : d → ℤ) : v n ∈ L := by
    unfold L b
    rw [← ZSpan.map]
    refine ⟨fun i => (n i : ℝ), ?_, rfl⟩
    refine ((Pi.basisFun ℝ d).mem_span_iff_repr_mem ℤ _).mpr fun i => ⟨n i, ?_⟩
    simp
  have H := lattice_image_bounds b v hv hL
  rw [← A.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card] at H
  exact H

theorem summable_lattice_gaussian (A : (d → ℝ) ≃L[ℝ] E) {c : ℝ} (hc : c < 0) :
    Summable (fun n : d → ℤ => Real.exp (c * ‖A (fun i => (n i : ℝ))‖ ^ 2)) := by
  let r : ℝ := -(Fintype.card d : ℝ) - 1
  obtain ⟨hf,hs⟩ := integer_image_bounds A
  refine Summable.of_norm_bounded_eventually (hs r (sub_lt_self _ one_pos)) ?_
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((rexp_neg_quadratic_isLittleO_rpow_atTop hc 0 r).bound zero_lt_one)
  refine (hf R).subset ?_
  intro n hn
  let v := A (fun i => (n i : ℝ))
  change ¬ ‖Real.exp (c * ‖v‖ ^ 2)‖ ≤ ‖v‖ ^ r at hn
  change ‖v‖ ≤ R
  by_contra! hlt
  apply hn
  simpa only [zero_mul, add_zero, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg v) r)] using hR ‖v‖ hlt.le

end
end FrontierPrime.Expanded
