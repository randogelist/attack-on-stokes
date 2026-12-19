import Main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHDirichletPart

/-!
# Use the compact Dirichlet theorem at the literal character interface

The input theorem is imported from the pinned GRH package. Only the
open half-plane away from 1 is used for products and quotients.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

theorem literal_primitive :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        χ.LFunction s = 0 → s.re = (1:ℝ)/2 :=
  _root_.LFunction_eq_zero_re_of_isPrimitive

theorem DirichletPart.regular {D : ℂ → ℂ} (h : DirichletPart D)
    {s : ℂ} (hs : 1/2 < s.re) (hne : s ≠ 1) :
    D s ≠ 0 ∧ DifferentiableAt ℂ D s := by
  induction h with
  | unit => exact ⟨one_ne_zero, differentiableAt_const _⟩
  | atom χ =>
    exact ⟨New.grh _ χ s hs (Or.inr hne), χ.differentiableAt_LFunction s (Or.inl hne)⟩
  | mul _ _ ha hb => exact ⟨mul_ne_zero ha.1 hb.1, ha.2.mul hb.2⟩
  | inv _ ha => exact ⟨inv_ne_zero ha.1, ha.2.inv ha.1⟩

theorem DirichletPart.nonzero {D : ℂ → ℂ} (h : DirichletPart D)
    {s : ℂ} (hs : 1 < s.re) : D s ≠ 0 := by
  have hn : s ≠ 1 := by intro e; rw [e, Complex.one_re] at hs; exact lt_irrefl _ hs
  exact (h.regular (by linarith : 1/2 < s.re) hn).1

#print axioms New.grh
#print axioms literal_primitive
#print axioms DirichletPart.regular

end Secondgen.Admission.OddURH

end
