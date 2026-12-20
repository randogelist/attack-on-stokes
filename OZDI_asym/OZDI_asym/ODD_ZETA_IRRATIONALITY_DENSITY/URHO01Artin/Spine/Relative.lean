import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHClassDeficit.Spine.Transport

/-!
# A completed relative zeta product supplies the O01 quotient

The relative completion is indexed by the upper field first. Its finite
factor is entire after removal of the archimedean factors. Division is
used only on the common half-plane of absolute convergence.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O01

open NumberField WX02.ClassTest

/-- The ordering of K and L agrees with PuncturedFactor K L. -/
def RelativeModel (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] : Prop :=
  ∃ (D : ClassDeficit.RelativeCompletion L K) (G : GammaData),
    (∀ i, 0 ≤ (G.shift i).re) ∧
    ∀ s : ℂ, 1 < s.re → D.arch s = exponential G s * gammaProd G s

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem RelativeModel.entire (h : RelativeModel K L) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta K s * q s := by
  obtain ⟨D, G, shifts, arch⟩ := h
  refine ⟨D.finiteValue G, D.finite_entire G, ?_⟩
  intro s hs
  have hn : dedekindZeta K s ≠ 0 := by
    rw [((WX03.Descent.row_log K).right s hs).2]
    exact Complex.exp_ne_zero _
  rw [D.finite_right G shifts arch s hs, mul_comm (dedekindZeta K s),
    div_mul_cancel₀ _ hn]

theorem RelativeModel.factor (h : RelativeModel K L) : SplitPNT.PuncturedFactor K L := by
  obtain ⟨q, hq, he⟩ := h.entire
  exact ⟨q, hq.differentiableOn, he⟩

theorem tower_of_relative_model (T : SplitPNT.Tower)
    (D : ∀ j, Infrastructure.FieldCompletion (T.stage j).K)
    (relative : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ),
      (K →ₐ[ℚ] (T.stage j).K) → RelativeModel K (T.stage j).K) :
    SplitPNT.TowerBackground T := by
  intro K fld nf _ _
  refine ⟨0, ?_⟩
  intro j _ i
  exact ⟨⟨D j⟩, (relative K j i).factor⟩

#print axioms RelativeModel.entire
#print axioms RelativeModel.factor
#print axioms tower_of_relative_model

end Secondgen.Admission.OddURH.O01

end
