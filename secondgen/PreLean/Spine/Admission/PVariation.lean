import PreLean.Spine.Admission.PFunctional
import PreLean.Foundations.A10FredholmVariation

/-!
# Finite determinant variations of the P-functional

The outer product is bilinear in the gradient and tangent. Its diagonal
therefore records their products without complex conjugation.
-/

noncomputable section

namespace Secondgen.Admission

open Secondgen.Foundations

def pOuter (I : Finset Index) (p : Poly) (h : Index → ℂ) :
    Matrix (Fin I.card) (Fin I.card) ℂ :=
  fun i j => gradient p (I.equivFin.symm i).1 * h (I.equivFin.symm j).1

theorem trace_pOuter (I : Finset Index) (p : Poly) (h : Index → ℂ) :
    (pOuter I p h).trace = PFunctional I p h :=
  (I.equivFin.symm.sum_comp (fun i : I => gradient p i.1 * h i.1)).trans
    (Finset.sum_coe_sort I (fun i => gradient p i * h i))

private theorem pOuter_variation (I : Finset Index) (p : Poly) (h : Index → ℂ)
    (f : ℂ →+ ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • (pOuter I p h).map f).det)
      (f (PFunctional I p h)) 0 := by
  rw [← trace_pOuter, AddMonoidHom.map_trace]
  exact A10.jacobi_matrix ((pOuter I p h).map f)

theorem pFunctional_re_variation (I : Finset Index) (p : Poly) (h : Index → ℂ) :
    HasDerivAt (fun t : ℝ => (1 + t • (pOuter I p h).map Complex.re).det)
      (PFunctional I p h).re 0 :=
  pOuter_variation I p h Complex.reAddGroupHom

theorem pFunctional_im_variation (I : Finset Index) (p : Poly) (h : Index → ℂ) :
    HasDerivAt (fun t : ℝ => (1 + t • (pOuter I p h).map Complex.im).det)
      (PFunctional I p h).im 0 :=
  pOuter_variation I p h Complex.imAddGroupHom

end Secondgen.Admission
