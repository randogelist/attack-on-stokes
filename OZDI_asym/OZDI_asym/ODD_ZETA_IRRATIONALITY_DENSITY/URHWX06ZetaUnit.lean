import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Mellin
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# WX-06. Removing the unit residue of the Riemann zeta function

First extend (s - 1) ζ(s) by its residue at one. Its divided difference
at one then supplies the entire correction to the Dirichlet series.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter
open scoped Classical Topology

private def zetaResidueProduct : ℂ → ℂ :=
  Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1

private theorem zetaResidueProduct_diff :
    DifferentiableOn ℂ zetaResidueProduct Set.univ := by
  have hc : ContinuousAt zetaResidueProduct 1 := by
    unfold zetaResidueProduct
    exact continuousAt_update_same.mpr riemannZeta_residue_one
  have hd : DifferentiableOn ℂ (fun s : ℂ => (s - 1) * riemannZeta s)
      (Set.univ \ {1}) := by
    intro s hs
    have hne : s ≠ 1 := hs.2
    have hid : DifferentiableAt ℂ (fun z : ℂ => z - 1) s :=
      differentiableAt_id.sub_const (1 : ℂ)
    exact (hid.mul (differentiableAt_riemannZeta hne)).differentiableWithinAt
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (f := zetaResidueProduct) (c := (1 : ℂ)) univ_mem).mp ⟨hd.congr ?_, hc⟩
  intro s hs
  unfold zetaResidueProduct
  rw [Function.update_of_ne (show s ≠ 1 from hs.2)]

/-- The regular part of ζ at one, with its removable value filled by the derivative. -/
def zetaUnit : ℂ → ℂ := dslope zetaResidueProduct 1

theorem zetaUnit_analytic : AnalyticOnNhd ℂ zetaUnit Set.univ := by
  have hd : DifferentiableOn ℂ zetaUnit Set.univ :=
    (Complex.differentiableOn_dslope (f := zetaResidueProduct)
      (c := (1 : ℂ)) univ_mem).mpr zetaResidueProduct_diff
  exact hd.analyticOnNhd isOpen_univ

theorem zetaUnit_eq {s : ℂ} (hs : s ≠ 1) :
    zetaUnit s = riemannZeta s - 1 / (s - 1) := by
  rw [zetaUnit, dslope_of_ne _ hs, slope_def_field]
  unfold zetaResidueProduct
  rw [Function.update_of_ne hs, Function.update_self]
  field_simp [sub_ne_zero.mpr hs] <;> ring

theorem zetaUnit_lseries {s : ℂ} (hs : 1 < s.re) :
    zetaUnit s = LSeries (fun _ => 1) s - 1 / (s - 1) := by
  have hne : s ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hs
    exact lt_irrefl _ hs
  change zetaUnit s = LSeries 1 s - 1 / (s - 1)
  rw [zetaUnit_eq hne, LSeries_one_eq_riemannZeta hs]

theorem zetaUnit_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun _ => 1) s :=
  LSeriesSummable_one_iff.mpr hs

#print axioms zetaUnit_analytic
#print axioms zetaUnit_eq
#print axioms zetaUnit_lseries
#print axioms zetaUnit_summable

end Secondgen.Admission.OddURH.WX06

end
