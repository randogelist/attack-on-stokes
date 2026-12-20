import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Chebotarev.Spine.Transfer
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main
import TheEndOfRH.Endpoints.GaloisDedekindRH.Statement

/-!
# O02. Interchange of exactly one frozen URH premise

The direct route assumes the arithmetic identity-class prime count.
The route from zero locations still requires the classical effective
Chebotarev theorem. The reverse route uses the existing mean descent.
All root proofs refer to one T. The selected corollaries retain the
project's selected family and pass O01, O03, O04, O05 and O06 unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02

open Infrastructure LanglandsAssembly SplitPNT TheEndOfRH TheEndOfRH.RHAxioms

/-- The outstanding classical theorem if the input must be Dedekind GRH
in its zero formulation. This is a proposition, with no global proof. -/
def EffectiveChebotarev : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    DedekindFieldRH K → ArithmeticCount K

theorem identity_count_of_galois_grh (effective : EffectiveChebotarev)
    (grh : GALOIS_DEDEKIND_RH) : CX_CHEBOTAREV_IDENTITY := by
  intro K fld nf gal
  exact effective K (grh K gal)

theorem O02_of_galois_grh (T : Tower) (effective : EffectiveChebotarev)
    (grh : GALOIS_DEDEKIND_RH) : CX_PNT_SPLIT_FOURTH T :=
  O02_of_identity_count T (identity_count_of_galois_grh effective grh)

/-- The reverse direction needs continuations only for the Galois fields
at which the zero statement is to be evaluated. -/
def GaloisContinuations : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    Nonempty (DedekindContinuation K)

theorem galois_grh_of_O02 {T : Tower} (data : TowerBackground T)
    (ex : GaloisContinuations) (prime : CX_PNT_SPLIT_FOURTH T) :
    GALOIS_DEDEKIND_RH := by
  intro K fld nf gal
  letI : IsGalois ℚ K := gal
  refine ⟨ex K, ?_⟩
  intro D s hs hz
  exact represented_line data (fourth_levels prime) D s hs hz

/-- No forward Chebotarev theorem is needed to deduce the zero statement
from the arithmetic count using the pre-existing tower analysis. -/
theorem galois_grh_of_count {T : Tower} (data : TowerBackground T)
    (ex : GaloisContinuations) (h : CX_CHEBOTAREV_IDENTITY) :
    GALOIS_DEDEKIND_RH :=
  galois_grh_of_O02 data ex (O02_of_identity_count T h)

theorem O02_iff_galois_grh {T : Tower} (data : TowerBackground T)
    (ex : GaloisContinuations) (effective : EffectiveChebotarev) :
    CX_PNT_SPLIT_FOURTH T ↔ GALOIS_DEDEKIND_RH :=
  ⟨galois_grh_of_O02 data ex, O02_of_galois_grh T effective⟩

/-- A local version. Neither all-field continuation existence nor the
global effective theorem is needed if both are supplied on cofinal levels
simultaneously. The returned estimate holds on the original tower. -/
theorem O02_iff_cofinal_counts {T : Tower} (data : TowerBackground T)
    (localData : UnboundedLevels (fun j =>
      Nonempty (DedekindContinuation (T.stage j).K) ∧
      (DedekindFieldRH (T.stage j).K → IdentityCount (T.stage j).K))) :
    CX_PNT_SPLIT_FOURTH T ↔ UnboundedLevels (fun j => IdentityCount (T.stage j).K) := by
  refine ⟨?_, O02_of_cofinal_counts⟩
  intro prime J
  obtain ⟨j, hJ, hj, ex, eff⟩ := localData J
  refine ⟨j, hJ, hj, eff ⟨ex, ?_⟩⟩
  intro D s hs hz
  exact represented_line data (fourth_levels prime) D s hs hz

/-- Only the second argument of the original receiver is replaced. -/
theorem URH_of_identity_count {T : Tower} (data : TowerBackground T)
    (hcount : CX_CHEBOTAREV_IDENTITY)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02_of_identity_count T hcount) g h f m

theorem URH_of_galois_grh {T : Tower} (data : TowerBackground T)
    (effective : EffectiveChebotarev) (grh : GALOIS_DEDEKIND_RH)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02_of_galois_grh T effective grh) g h f m

#print axioms identityPrime_iff
#print axioms identityPi_eq
#print axioms arithmetic_iff_count
#print axioms degreeR_pos
#print axioms countLT_succ
#print axioms hit_bounds
#print axioms weight_eq
#print axioms weighted_nonneg
#print axioms absorb_log
#print axioms power_of_count
#print axioms power_of_strict
#print axioms discrepancy_bound
#print axioms invLog_integrable
#print axioms li_increment
#print axioms weighted_step
#print axioms abel_prefix
#print axioms abel_lower
#print axioms weighted_lower
#print axioms sharp_of_power_count
#print axioms sharp_of_count
#print axioms sharp_of_strict
#print axioms all_riesz_of_arithmetic
#print axioms fourth_of_count
#print axioms split_of_cofinal_counts
#print axioms O02_of_cofinal_counts
#print axioms O02_of_strict_counts
#print axioms cofinal_counts
#print axioms O02_of_identity_count
#print axioms identity_count_of_galois_grh
#print axioms O02_of_galois_grh
#print axioms galois_grh_of_O02
#print axioms galois_grh_of_count
#print axioms O02_iff_galois_grh
#print axioms O02_iff_cofinal_counts
#print axioms URH_of_identity_count
#print axioms URH_of_galois_grh

end Secondgen.Admission.OddURH.O02

end
