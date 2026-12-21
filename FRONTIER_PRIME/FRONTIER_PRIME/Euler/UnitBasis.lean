import FRONTIER_PRIME.Euler.UnitAction
import FRONTIER_PRIME.Euler.ArchChart

/-! The transverse coordinates take powers of the fundamental units
to the chosen integer basis of the Dirichlet lattice. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]
attribute [local instance] logAction

def exponentEquiv : Powers K ≃ ↥(unitLattice K) :=
  (basisUnitLattice K).equivFun.symm.toEquiv

theorem exponentEquiv_log (n : Powers K) :
    (exponentEquiv K n).val = logEmbedding K (Additive.ofMul (unitProduct K n)) := by
  have he : Additive.ofMul (unitProduct K n) =
      ∑ i, (n i) • Additive.ofMul (fundSystem K i) := by
    rw [unitProduct, ofMul_prod]
    rfl
  rw [he, map_sum]
  simp_rw [map_zsmul, logEmbedding_fundSystem]
  change ((basisUnitLattice K).equivFun.symm n : logSpace K) = _
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul]

theorem chart_translate (n : Powers K) (u : PlaceVector K) :
    ((archChart K).symm (n +ᵥ u)).2 = exponentEquiv K n +ᵥ ((archChart K).symm u).2 := by
  rw [logAction_apply, map_add, chart_unit, Prod.snd_add]
  change logEmbedding K (Additive.ofMul (unitProduct K n)) + _ =
    (exponentEquiv K n).val + _
  rw [exponentEquiv_log]

end
end FrontierPrime.Expanded.IdealOrbit
