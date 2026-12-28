import TheEndOfRH.GL2ScaledFailures.Spine.Reduction
import TheEndOfRH.GL2LitSym.main

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled

open Filter GrandRHGL12.Arithmetic R07GL2.GoodGrid R07GL2.GoodEuler R07GL2.LitSym
open scoped NumberField ENNReal Topology Classical

universe u
variable {K : Type u} [Field K] [NumberField K]

/-- The arithmetic declaration contains only good Hecke grid counts.
This direction requires no analytic realization. -/
theorem GL2_SCALED_FAILURES_OF_WX03 (h : WX03.{u}) : ScaledFailures.{u} :=
  scaled_of_WX03 h

/-- Under the existing Riesz identity, vanishing scaled lower limit and
cofinally many perfectly passing grids are equivalent. -/
theorem GL2_WX03_IFF_SCALED_FAILURES (D : FamilyData.{u})
    (rows : ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L),
      Nonempty (RieszIdentity (D.dataAt L) F)) :
    WX03.{u} ↔ ScaledFailures.{u} := by
  refine ⟨scaled_of_WX03, ?_⟩
  intro h L _ _ F M
  obtain ⟨R⟩ := rows L F
  exact (cofinal_iff_zero R).mpr (h L F) M

/-- The old conditional route also proves the new declaration, with
exactly its original local laws, comparison data and conjectural lifts. -/
theorem GL2_SCALED_FAILURES_OF_CX_LIT_SYM (D : FamilyData.{u})
    (laws : ∀ (L : Type u) [Field L] [NumberField L], LocalLaws (D.dataAt L))
    (rows : ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L),
      Nonempty (Comparison (D.dataAt L) F))
    (cx : CX_LIT_SYM D) : ScaledFailures.{u} :=
  scaled_of_WX03 (GL2_WX03_OF_CX_LIT_SYM D laws rows cx)

end R07GL2.Scaled
end
