import EmporerGRH.Spine.Freeze
import UniversalRH.AxiomaticContext

/-! The selected formulation uses the project's fixed family data.
No Universal RH or Master premise is imported as a proof. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
open TheEndOfRH TheEndOfRH.RHAxioms Filter

theorem selected_iff_remaining :
    UNIVERSAL_RH selectedUniversal ↔ Line (remaining RHAX00_FAMILY_DATA) :=
  root_iff_remaining RHAX00_FAMILY_DATA

theorem selected_iff_site (t : ℕ) :
    UNIVERSAL_RH selectedUniversal ↔
      sample (shift^[t] (origin (residualCert RHAX00_FAMILY_DATA).location.rows)) = 0 :=
  root_iff_site RHAX00_FAMILY_DATA t

theorem selected_iff_eventual_small :
    UNIVERSAL_RH selectedUniversal ↔ ∀ᶠ t : ℕ in atTop,
      sample (shift^[t] (origin (residualCert RHAX00_FAMILY_DATA).location.rows)) < 1 :=
  root_iff_eventual_small RHAX00_FAMILY_DATA

#print axioms selected_iff_remaining
#print axioms selected_iff_site
#print axioms selected_iff_eventual_small

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
