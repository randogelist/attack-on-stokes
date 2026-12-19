import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrimeClosure
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHFactorTest

/-!
# Conditional Universal RH at the selected family

All family maps, analytic inputs and arithmetic estimates are parameters.
This target also provides a one-family version when the motivic zeros
are covered by the same Grand family.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic

def FactorTests {ι : Type} {Z : ι → ℂ → Prop} (W : OddReconstruction Z)
    (A : ∀ i, Factorization (W.adapter.data i)) : Prop :=
  ∀ i, FactorBound (A i).factor (W.prime i)

theorem canonical_iff_factors (F : RHFamilyData) (C : DownwardProviders F)
    (G : OddReconstruction F.grand.nontrivialZero)
    (M : OddReconstruction F.motivic.marked.nontrivialZero)
    (A : ∀ i, Factorization (G.adapter.data i))
    (B : ∀ i, Factorization (M.adapter.data i)) :
    UNIVERSAL_RH (canonicalFamily F) ↔ FactorTests G A ∧ FactorTests M B := by
  rw [canonical_iff_grand_motivic F C]
  exact and_congr (forall_congr' fun i => G.iff_factor i (A i))
    (forall_congr' fun i => M.iff_factor i (B i))

theorem selected_urh_iff_factors (C : DownwardProviders selectedFamilies)
    (G : OddReconstruction selectedFamilies.grand.nontrivialZero)
    (M : OddReconstruction selectedFamilies.motivic.marked.nontrivialZero)
    (A : ∀ i, Factorization (G.adapter.data i))
    (B : ∀ i, Factorization (M.adapter.data i)) :
    UNIVERSAL_RH selectedUniversal ↔ FactorTests G A ∧ FactorTests M B :=
  canonical_iff_factors selectedFamilies C G M A B

/-- Two sectors with independent reconstruction. The Grand statistic is
the one in the given family. The motivic strip carrier has no statistic
field, so the motivic constructor supplies its own. -/
theorem selected_urh_of_factors (C : DownwardProviders selectedFamilies)
    (G : OddReconstruction selectedFamilies.grand.nontrivialZero)
    (M : OddReconstruction selectedFamilies.motivic.marked.nontrivialZero)
    (A : ∀ i, Factorization (G.adapter.data i))
    (B : ∀ i, Factorization (M.adapter.data i))
    (ident : G.prime = selectedFamilies.grand.primeStatistic)
    (grand : ∀ i, FactorBound (A i).factor (selectedFamilies.grand.primeStatistic i))
    (motivic : FactorTests M B) :
    UNIVERSAL_RH selectedUniversal := by
  refine (selected_urh_iff_factors C G M A B).mpr ⟨?_,motivic⟩
  intro i
  rw [ident]
  exact grand i

/-- An additional motivic cover allows a single family reconstruction.
The registered AHVRPNT family theorem discharges the prime limits. -/
theorem canonical_urh_of_ahvrpnt (F : RHFamilyData) (C : DownwardProviders F)
    (cover : ZeroCover F.motivic.marked (grandMarked F.grand))
    {G : GlobalPLSIAdapter F.grand.nontrivialZero}
    {H : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G H P)
    (ident : E.primeStatistic = F.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : ∀ i, Factorization (G.data i))
    (bound : ∀ i, FactorBound (A i).factor (F.grand.primeStatistic i)) :
    UNIVERSAL_RH (canonicalFamily F) := by
  have hg : GRAND_RH F.grand := by
    intro i
    apply ((fromAHVRPNT E dec).iff_factor i (A i)).mpr
    change FactorBound (A i).factor (E.primeStatistic i)
    rw [ident]
    exact bound i
  exact (canonical_iff_grand_motivic F C).mpr ⟨hg,restrictRH cover hg⟩

theorem selected_urh_of_ahvrpnt (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    {H : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G H P)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : ∀ i, Factorization (G.data i))
    (bound : ∀ i, FactorBound (A i).factor (selectedFamilies.grand.primeStatistic i)) :
    UNIVERSAL_RH selectedUniversal :=
  canonical_urh_of_ahvrpnt selectedFamilies C cover E ident dec A bound

#print axioms New.grh
#print axioms literal_dirichlet_line
#print axioms literal_degree_one
#print axioms canonical_iff_grand_motivic
#print axioms CenteredDivisor.readout
#print axioms movingReadout
#print axioms testIntegral_le
#print axioms testIntegral_tendsto
#print axioms fromAHVRPNT
#print axioms OddReconstruction.iff_prime
#print axioms canonical_iff_prime
#print axioms odd_log_derivative_tendsto
#print axioms Factorization.approx
#print axioms FactorBound.prime
#print axioms OddReconstruction.iff_factor
#print axioms canonical_iff_factors
#print axioms canonical_urh_of_ahvrpnt
#print axioms selected_iff_grand_motivic
#print axioms selected_iff_prime
#print axioms selected_urh_of_odd_primes
#print axioms selected_urh_iff_factors
#print axioms selected_urh_of_factors
#print axioms selected_urh_of_ahvrpnt

end Secondgen.Admission.OddURH

end
