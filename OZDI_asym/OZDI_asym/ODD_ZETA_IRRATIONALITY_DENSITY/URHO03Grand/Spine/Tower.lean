import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Chebotarev.main
import LanglandsAssembly.GrandRHArithmeticSkeleton

/-! The tower's trivial GL(1) character and the effective estimate are
separate. No uniformity of the constants in the field is required. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O03

open LanglandsAssembly TheEndOfRH Infrastructure SplitPNT

variable {T : Tower} {U : GrandRHArithmeticSkeleton.AutomorphicUniverse}

/-- The two classical suppliers suffice for the first root. -/
theorem tower_of_relative (T : Tower) (D : ∀ j, FieldCompletion (T.stage j).K)
    (relative : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ),
      (K →ₐ[ℚ] (T.stage j).K) → PuncturedFactor K (T.stage j).K) :
    TowerBackground T := by
  intro K fld nf _ _
  exact ⟨0, fun j _ i => ⟨⟨D j⟩, relative K j i⟩⟩

/-- Only one continuation needs to match the standard L-function. -/
theorem dedekind_of_trivial {K : Type} [Field K] [NumberField K]
    (D : FieldCompletion K)
    (model : ∃ k : U.NumberField, ∃ π : U.Cuspidal k 1,
      WX01.OmitsFactors D.continuation.value (U.standardL k 1 π))
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    DedekindFieldRH K := by
  obtain ⟨k, π, matchL⟩ := model
  refine DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION D.continuation ?_
  intro s hs hz
  exact cx k 1 Nat.zero_lt_one π s hs.1 hs.2 ((matchL.zero_iff hs).mp hz)

/-- Cofinal stages must carry both the identification and the
fieldwise theorem at the same index. -/
def TrivialStages (T : Tower) (U : GrandRHArithmeticSkeleton.AutomorphicUniverse) : Prop :=
  UnboundedLevels (fun j => ∃ D : FieldCompletion (T.stage j).K,
    (∃ k : U.NumberField, ∃ π : U.Cuspidal k 1,
      WX01.OmitsFactors D.continuation.value (U.standardL k 1 π)) ∧
    (DedekindFieldRH (T.stage j).K → O02.ArithmeticCount (T.stage j).K))

theorem cofinal_of_grand (stages : TrivialStages T U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UnboundedLevels (fun j => O02.IdentityCount (T.stage j).K) := by
  intro J
  obtain ⟨j, hJ, hj, D, model, estimate⟩ := stages J
  have hd := dedekind_of_trivial D model cx
  exact ⟨j, hJ, hj, (O02.arithmetic_iff_count (T.stage j).K).mp (estimate hd)⟩

theorem O02_of_trivial_stages (stages : TrivialStages T U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) : CX_PNT_SPLIT_FOURTH T :=
  O02.O02_of_cofinal_counts (T := T) (cofinal_of_grand stages cx)

theorem stages_of_effective (D : ∀ j, FieldCompletion (T.stage j).K)
    (trivial : UnboundedLevels (fun j => ∃ k : U.NumberField, ∃ π : U.Cuspidal k 1,
      WX01.OmitsFactors (D j).continuation.value (U.standardL k 1 π)))
    (effective : O02.EffectiveChebotarev) : TrivialStages T U := by
  intro J
  obtain ⟨j, hJ, hj, h⟩ := trivial J
  exact ⟨j, hJ, hj, D j, h, effective (T.stage j).K⟩

end Secondgen.Admission.OddURH.O03

end
