import URHCXSpine.Spine.Assembly

/-!
# URH from the five explicit inputs of the revised arithmetic spine

Prelean candidate. No exhaustive instance or conjectural estimate is asserted.
The earlier checkpoints are first_cubic and through_standards. The two endpoints differ only in how
the final finite descent is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace URHCXSpine
open LanglandsAssembly TheEndOfRH

/-- Exact project predicate for the independently specified target U.
The hypotheses include the tower, family and completion realization data. -/
theorem urh_of_five (U : UniversalCompletedLFamily)
    (T : Tower) (F : Families T) (R : Registry F) (L : Occurrence R U)
    (ta : T.Analysis) (fa : F.Analysis) (marks : L.Readout)
    (cx1 : CX_ARITHMETIC_CI_RUN) (cx2 : CX_2 T.data) (cx3 : CX_3 F) (cx4 : CX_4 F)
    (cx5 : CX_5 (baseOrder F) R.motive R.cofactor) :
    UNIVERSAL_RH U := by
  have base := through_standards T F ta fa cx1 cx2 cx3 cx4
  have withMotives := stage7 R base cx5
  exact stage8 L marks withMotives

/-- Arithmetic alternative for CX₅. Choose the children and the cofactor
before the point, and match the actual logarithmic derivative columns. -/
def CX_5_arithmetic {T : Tower} {F : Families T} (R : Registry F)
    (A : DescentEulerRows (Base F) R.Motive R.Auxiliary) : Prop :=
  ∃ depth : R.Motive → ℕ, ∀ m : R.Motive,
    ∃ r : DescentNode (Base F) R.Motive R.Auxiliary,
      r.Earlier depth m ∧
      (∀ z, Right z → 0 ≤ R.cofactor r.auxiliary z) ∧ r.Matches A m

theorem urh_of_arithmetic (U : UniversalCompletedLFamily)
    (T : Tower) (F : Families T) (R : Registry F) (L : Occurrence R U)
    (ta : T.Analysis) (fa : F.Analysis) (marks : L.Readout)
    (A : DescentEulerRows (Base F) R.Motive R.Auxiliary)
    (readout : A.Readout (baseOrder F) R.motive R.cofactor)
    (cx1 : CX_ARITHMETIC_CI_RUN) (cx2 : CX_2 T.data) (cx3 : CX_3 F) (cx4 : CX_4 F)
    (cx5 : CX_5_arithmetic R A) :
    UNIVERSAL_RH U := by
  obtain ⟨depth, certificates⟩ := cx5
  exact urh_of_five U T F R L ta fa marks cx1 cx2 cx3 cx4
    (CX_5_of_euler A readout depth certificates)

end URHCXSpine
end
