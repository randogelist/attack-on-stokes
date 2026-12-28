import RoyalCourtWOB.Spine.Reduction

/-!
Tachtsis, JSL, DOI 10.1017/jsl.2024.71, section 6(1), last clause.
PreLean r1. This is a relative reduction. The construction of the
class and the verification of the forcing inputs remain separate.
-/
namespace RoyalCourtWOB

open Codes

set_option autoImplicit false

universe u

/-- Conditional reduction with the actual obstructed set of subsets of omega. -/
theorem TACHTSIS_WOB_WITNESS
    {M : Z → Prop} {old B : Family} {r : BaseRel}
    {G : Graph} {stages : Stage → Prop} {ι : Type u} [LinearOrder ι]
    {rank : Edge → ι} (ctx : SharedReals M) (pos : GroundData M old B r)
    (neg : MatchingData M G stages rank) :
    ObjectWob M ∧ Obstruction M (familyCode (edgeFilter G)) :=
  ⟨pos.positive, neg.negative ctx⟩

/-- Both sides refer to one and the same class predicate M. -/
theorem TACHTSIS_WOB_REDUCTION
    {M : Z → Prop} {old B : Family} {r : BaseRel}
    {G : Graph} {stages : Stage → Prop} {ι : Type u} [LinearOrder ι]
    {rank : Edge → ι} (ctx : SharedReals M) (pos : GroundData M old B r)
    (neg : MatchingData M G stages rank) :
    ObjectWob M ∧ ¬ ObjectBPI M := by
  obtain ⟨hw, hb⟩ := TACHTSIS_WOB_WITNESS ctx pos neg
  exact ⟨hw, obstruction_not_bpi hb⟩

end RoyalCourtWOB
