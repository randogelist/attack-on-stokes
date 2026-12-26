import TheEndOfRH.GL2LitSymClassical.Spine.Stable
import TheEndOfRH.GL2LitSymClassical.Spine.Removed

/-! Plug the actual infinite convolution into the one-scale Riesz estimate. -/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.GoodGrid Filter
open scoped NumberField Classical BigOperators

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K} {F : CuspEigen K}

/-- The Mellin transform of the Riesz weight at 1+t. -/
def residueWeight (p : ℕ) (t : ℝ) : ℝ :=
  (p.factorial : ℝ) / ∏ j ∈ Finset.range (p+1), (1 + t + (j : ℝ))

/-- One unspecialized analytic expansion, with no free coefficient
sequence and no grid condition. Existence for the actual self-pair
still requires analytic continuation and the contour calculation. -/
structure RieszIdentity (D : Parameters K) (F : CuspEigen K) where
  regular : RegularPart K
  residue : ℝ
  positive : 0 < residue
  C : ℝ
  hC : 0 ≤ C
  estimate : ∀ᶠ Y : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (1/4),
    |riesz (smoothing K) Y (eulerSeries F) t -
        (residue * residueWeight (smoothing K) t * (Y : ℝ)^(1+t) +
          reflected D F regular t)| ≤ C / Real.sqrt (Y : ℝ)

def RieszIdentity.row (h : RieszIdentity D F) : OneScale F (reflected D F h.regular) where
  series := eulerSeries F
  agree := coeff_eq_eulerSeries F
  mainTerm := fun t => h.residue * residueWeight (smoothing K) t
  bound := h.C
  nonneg := h.hC
  expansion := by
    filter_upwards [h.estimate] with Y hY
    intro t ht
    refine ⟨riesz (smoothing K) Y (eulerSeries F) t -
      (h.residue * residueWeight (smoothing K) t * (Y : ℝ)^(1+t) +
        reflected D F h.regular t), ?_, hY t ht⟩
    ring

def RieszIdentity.comparison (h : RieszIdentity D F) : Comparison D F :=
  buildComparison h.regular h.row

end R07GL2.LitSym
end
