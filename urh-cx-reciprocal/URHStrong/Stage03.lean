import URHStrong.Spine.RowExclusion
import URHStrong.PartA

/-!
Stage 03 proves the implication for each fixed registry and family.
Its proof uses neither PartA nor any proposed realization of the rows.
The final corollary combines that implication with Stage 01 and keeps
the remaining arithmetic-to-analytic input explicit.
-/
set_option autoImplicit false
noncomputable section

namespace URHStrong
open LanglandsAssembly TheEndOfRH

theorem stage03_unconditional (R : Set Row) (U : UniversalCompletedLFamily) :
    Stage03 R U :=
  stage03_of_exclusion R U rowExclusion

theorem urh_of_partB (R : Set Row) (U : UniversalCompletedLFamily) :
    PartB R U → UNIVERSAL_RH U :=
  stage03_unconditional R U

theorem urh_of_stage02 (R : Set Row) (U : UniversalCompletedLFamily)
    (bridge : Stage02 R U) : UNIVERSAL_RH U :=
  urh_of_partB R U (bridge partA_unconditional)

end URHStrong
end

#print axioms URHStrong.pick_growth
#print axioms URHStrong.harmonic_extension
#print axioms URHStrong.zeros_decay
#print axioms URHStrong.propagate
#print axioms URHStrong.Exclusion.zero_factor
#print axioms URHStrong.Exclusion.approximation
#print axioms URHStrong.rowExclusion
#print axioms URHStrong.stage03_unconditional
#print axioms URHStrong.urh_of_partB
#print axioms URHStrong.urh_of_stage02
