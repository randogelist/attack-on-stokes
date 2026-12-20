import RHRedURH.SplitCX
import RHRedURH.ArtinCX
import RHRedURH.CharacterCX

/-!
Two applications to the fixed selected family. The split route asks for
a signed discrepancy at cofinal levels. Direct descent instead asks for
a fixed product identity at each chosen level. Neither construction
asserts that a tower of such levels or the selected row data exists.
-/

set_option autoImplicit false
noncomputable section

namespace RHRedURH

open NumberField LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open Secondgen.Admission.OddURH
open Secondgen.Admission.OddURH.Infrastructure
open Secondgen.Admission.OddURH.SplitPNT

variable {T : Tower} {A : NativeArtinMeromorphicFamily}

/-- The principal contribution has already been paid for in splitCX_of_gap. -/
theorem attachedSix (data : TowerBackground T) (gap : SplitGap T)
    (rows : UpperRows selectedFamilies) : UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (splitCX_of_gap gap) (attachedGrand rows.grandRows)
    (attachedSector rows.general) (attachedSector rows.finite) (attachedSector rows.motivic)

theorem attachedArtinSix
    (complete : ∃ J : ℕ, ∀ j : ℕ, J ≤ j → Nonempty (FieldCompletion (T.stage j).K))
    (p : O01.TailProducts T A) (rest : ResidualArtin A) (gap : SplitGap T)
    (rows : UpperRows selectedFamilies) : UNIVERSAL_RH selectedUniversal :=
  attachedSix (towerBackground_of_residual complete p rest) gap rows

def CofinalDivisors (T : Tower) : Prop :=
  UnboundedLevels (fun j => ∃ D : DedekindContinuation (T.stage j).K, TwistDivisor D.value)

/-- The upper continuation is used at the transported zero, with no division
by a zeta value. The analytic identity is independent of that zero. -/
theorem fieldLineOfDivisors (tail : O01.TailFactors T) (levels : CofinalDivisors T)
    {K : Type} [Field K] [NumberField K] (D : DedekindContinuation K)
    (s : ℂ) (hs : InCriticalStrip s) (hz : D.value s = 0) : s.re = (1:ℝ)/2 := by
  by_cases hem : Embedded K
  · exact (Embedded.field hem).2 D s hs hz
  obtain ⟨J, after⟩ := tail K hem ⟨D⟩
  obtain ⟨B, embeds⟩ := T.covers K
  obtain ⟨j, hj, _, E, witness⟩ := levels (max J B)
  obtain ⟨i⟩ := embeds j ((le_max_right J B).trans hj)
  have fac := after j ((le_max_left J B).trans hj) i
  exact witness.line hs (transfer_of_factor fac D E hs hz)

theorem literalOfDivisors (tail : O01.TailFactors T) (levels : CofinalDivisors T) :
    REPRESENTED_DEDEKIND_RH literalDedekindFamily := by
  intro L s hz
  change InCriticalStrip s ∧ L.val s = 0 at hz
  obtain ⟨K, f, nf, D, hD⟩ := L.property
  let _ : Field K := f
  let _ : NumberField K := nf
  apply fieldLineOfDivisors tail levels D s hz.1
  rw [hD]
  exact hz.2

theorem attachedCofinal (tail : O01.TailFactors T) (levels : CofinalDivisors T)
    (rows : UpperRows selectedFamilies) : UNIVERSAL_RH selectedUniversal :=
  withLiteral (F := selectedFamilies) rows (literalOfDivisors tail levels)

theorem attachedArtinCofinal (p : O01.TailProducts T A) (rest : ResidualArtin A)
    (levels : CofinalDivisors T) (rows : UpperRows selectedFamilies) :
    UNIVERSAL_RH selectedUniversal :=
  attachedCofinal (tailFactors_of_residual p rest) levels rows

#print axioms dirichletArtinCX
#print axioms cyclotomicEntire
#print axioms artinCX_of_residual
#print axioms fieldLineOfDivisors
#print axioms literalOfDivisors
#print axioms attachedSix
#print axioms attachedArtinSix
#print axioms attachedCofinal
#print axioms attachedArtinCofinal

end RHRedURH

end
