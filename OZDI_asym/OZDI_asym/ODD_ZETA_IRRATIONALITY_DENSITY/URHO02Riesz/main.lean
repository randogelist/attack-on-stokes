import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Mean
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Mass
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Chebotarev.main

/-!
The split-prime root, the fourth-power estimate for the actual field
coefficients and the all-integer field mean are equivalent on the same
tower. The implication from literal GRH to the field estimate is separate.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open SplitPNT Infrastructure TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly

def FieldLevels (T : Tower) : Prop :=
  UnboundedLevels (fun j => FieldFourth (T.stage j).K (exponent j))

theorem O02_of_field_riesz {T : Tower} (h : FieldLevels T) : CX_PNT_SPLIT_FOURTH T := by
  intro J
  obtain ⟨j, hJ, hj, hjK⟩ := h J
  exact ⟨j, hJ, hj, fourth_of_fieldFourth (T.stage j).K (exponent_range hj).1 hjK⟩

theorem O02_iff_field_riesz (T : Tower) : CX_PNT_SPLIT_FOURTH T ↔ FieldLevels T := by
  refine ⟨?_, O02_of_field_riesz⟩
  intro h J
  obtain ⟨j, hJ, hj, hjK⟩ := h J
  exact ⟨j, hJ, hj, fieldFourth_of_fourth (T.stage j).K hjK⟩

theorem O02_iff_mean_levels (T : Tower) : CX_PNT_SPLIT_FOURTH T ↔ MeanLevels T := by
  refine ⟨fourth_levels, ?_⟩
  intro h J
  obtain ⟨j, hJ, hj, hm⟩ := h J
  exact ⟨j, hJ, hj, fourth_of_mean (T.stage j).K (exponent_range hj).1 hm⟩

/-- An open analytic implication. Constants may depend on the field and exponent. -/
def DedekindRieszLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    DedekindFieldRH K → ∀ a : ℝ, 1/2 < a → FieldFourth K a

theorem lower_iff_prefix :
    DedekindRieszLower ↔
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
        DedekindFieldRH K → WX06.Lower (fieldError K) := by
  constructor
  · intro h K fld nf gal rh
    apply (lower_iff_fourth K).mpr
    exact fun a ha => fourth_of_fieldFourth K ha (h K rh a ha)
  · intro h K fld nf gal rh a ha
    exact fieldFourth_of_fourth K ((lower_iff_fourth K).mp (h K rh) a ha)

theorem lower_of_effective (h : O02.EffectiveChebotarev) : DedekindRieszLower := by
  intro K fld nf gal rh a ha
  exact fieldFourth_of_fourth K
    (O02.fourth_of_count K ((O02.arithmetic_iff_count K).mp (h K rh)) ha)

theorem O02_of_grh_and_riesz (T : Tower) (bridge : DedekindRieszLower)
    (grh : GALOIS_DEDEKIND_RH) : CX_PNT_SPLIT_FOURTH T := by
  apply O02_of_field_riesz
  intro J
  let j := max J 3
  have hj : 3 ≤ j := le_max_right _ _
  exact ⟨j, le_max_left _ _, hj, bridge (T.stage j).K (grh _ (T.stage j).gal)
    _ (exponent_range hj).1⟩

theorem O02_iff_grh_via_riesz {T : Tower} (data : TowerBackground T)
    (ex : O02.GaloisContinuations) (bridge : DedekindRieszLower) :
    CX_PNT_SPLIT_FOURTH T ↔ GALOIS_DEDEKIND_RH :=
  ⟨O02.galois_grh_of_O02 data ex, O02_of_grh_and_riesz T bridge⟩

theorem URH_of_field_riesz {T : Tower} (data : TowerBackground T)
    (cx : FieldLevels T)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02_of_field_riesz cx) g h f m

theorem URH_of_grh_and_riesz {T : Tower} (data : TowerBackground T)
    (bridge : DedekindRieszLower) (grh : GALOIS_DEDEKIND_RH)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02_of_grh_and_riesz T bridge grh) g h f m

#print axioms splitRow_norm_le
#print axioms degree_one_of_atNorm
#print axioms field_split_at_prime
#print axioms field_split_prime_match
#print axioms prime_match_riesz
#print axioms splitRow_log
#print axioms fieldLambda_nonneg
#print axioms riesz_mono
#print axioms split_le_field
#print axioms fieldFourth_of_fourth
#print axioms paired_le_field
#print axioms riesz_discard
#print axioms fourth_of_fieldFourth
#print axioms fourth_iff_fieldFourth
#print axioms fieldError_one
#print axioms field_prefix
#print axioms field_prefix_total
#print axioms field_riesz_exact
#print axioms fieldFourth_of_mean
#print axioms fourth_of_mean
#print axioms fourth_iff_mean
#print axioms fieldFourth_iff_mean
#print axioms lower_iff_fourth
#print axioms reciprocal_kernel_le
#print axioms mass_le_first_pole
#print axioms reciprocal_mass_summable
#print axioms reciprocal_mass_of_expansion
#print axioms field_reciprocal_mass
#print axioms O02_of_field_riesz
#print axioms O02_iff_field_riesz
#print axioms O02_iff_mean_levels
#print axioms lower_iff_prefix
#print axioms lower_of_effective
#print axioms O02_of_grh_and_riesz
#print axioms O02_iff_grh_via_riesz
#print axioms URH_of_field_riesz
#print axioms URH_of_grh_and_riesz

end Secondgen.Admission.OddURH.O02Riesz

end
