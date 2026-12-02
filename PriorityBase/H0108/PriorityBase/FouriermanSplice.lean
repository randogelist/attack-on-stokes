import Mathlib.Analysis.Calculus.ContDiff.Defs

open scoped Topology

namespace Mejor.Fourierman

/-- Smooth representatives that agree on their open overlap splice to a smooth
representative on the union, with exact agreement on both original domains. -/
theorem exists_smooth_splice {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop (WithTop ℕ)} {A B : Set E} (hA : IsOpen A) (hB : IsOpen B)
    {f g : E → F} (hf : ContDiffOn ℝ n f A) (hg : ContDiffOn ℝ n g B)
    (hmatch : Set.EqOn f g (A ∩ B)) :
    ∃ U : E → F, ContDiffOn ℝ n U (A ∪ B) ∧ Set.EqOn U f A ∧ Set.EqOn U g B := by
  classical
  let U : E → F := fun x => if x ∈ A then f x else g x
  have hleft : Set.EqOn U f A := by
    intro x hx
    simp [U, hx]
  have hright : Set.EqOn U g B := by
    intro x hx
    by_cases h : x ∈ A
    · simpa [U, h] using hmatch (show x ∈ A ∩ B from ⟨h, hx⟩)
    · simp [U, h]
  refine ⟨U, ?_, hleft, hright⟩
  intro x hx
  rcases hx with hx | hx
  · have heq : U =ᶠ[𝓝 x] f := by
      filter_upwards [hA.mem_nhds hx] with y hy
      exact hleft hy
    exact ((hf.contDiffAt (hA.mem_nhds hx)).congr_of_eventuallyEq heq).contDiffWithinAt
  · have heq : U =ᶠ[𝓝 x] g := by
      filter_upwards [hB.mem_nhds hx] with y hy
      exact hright hy
    exact ((hg.contDiffAt (hB.mem_nhds hx)).congr_of_eventuallyEq heq).contDiffWithinAt

end Mejor.Fourierman

#print axioms Mejor.Fourierman.exists_smooth_splice
