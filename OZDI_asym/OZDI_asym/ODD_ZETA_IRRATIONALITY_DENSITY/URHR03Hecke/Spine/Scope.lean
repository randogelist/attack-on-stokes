import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO04Hecke.main

/-!
The abstract strip interface permits an off-line zero in either Hecke
coordinate. This tests the need for arithmetic identification and makes
no assertion about any genuine Hecke character.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.R03.Scope

open LanglandsAssembly TheEndOfRH

def bad : StripLFamily where
  Object := Unit
  value := fun _ s => s - 1/4
  holomorphic := fun _ => differentiableOn_id.sub (differentiableOn_const _)
  nonzero := by
    intro _
    refine ⟨(1 : ℂ)/2, ?_, ?_⟩ <;> norm_num [InCriticalStrip]

theorem bad_mark : bad.marked.nontrivialZero () ((1 : ℂ)/4) := by
  change InCriticalStrip ((1 : ℂ)/4) ∧ (1 : ℂ)/4 - 1/4 = 0
  norm_num [InCriticalStrip]

theorem bad_not_rh : ¬ bad.RH := by
  intro line
  have h := line () _ bad_mark
  norm_num at h

theorem bad_no_gl1 {U : GrandRHArithmeticSkeleton.AutomorphicUniverse}
    (cx : O04.GL1_GRH U) : ¬ O04.GL1Model bad U :=
  fun model => bad_not_rh (O04.line_of_gl1 model cx)

theorem replace_hecke (F : RHFamilyData) :
    ¬ UNIVERSAL_RH (canonicalFamily { F with hecke := bad }) := by
  intro h
  exact bad_not_rh (restrictRH (canonicalGeneralHeckeCover literalDirichletFamily
    (canonicalData { F with hecke := bad })) h)

theorem replace_finite_hecke (F : RHFamilyData) :
    ¬ UNIVERSAL_RH (canonicalFamily { F with finiteHecke := bad }) := by
  intro h
  exact bad_not_rh (restrictRH (canonicalFiniteHeckeCover literalDirichletFamily
    (canonicalData { F with finiteHecke := bad })) h)

end Secondgen.Admission.OddURH.R03.Scope

end
