import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrimeTest

/-! Conditional closure for the existing Universal RH root. The remaining
inequalities concern finite tests on Grand and motivic objects only. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly

def PrimeTests {ι : Type} {Z : ι → ℂ → Prop} (W : OddReconstruction Z) : Prop :=
  ∀ i, PrimeBound (W.adapter.data i) (W.prime i)

theorem canonical_iff_prime (F : RHFamilyData) (C : DownwardProviders F)
    (G : OddReconstruction F.grand.nontrivialZero)
    (M : OddReconstruction F.motivic.marked.nontrivialZero) :
    UNIVERSAL_RH (canonicalFamily F) ↔ PrimeTests G ∧ PrimeTests M := by
  rw [canonical_iff_grand_motivic F C]
  exact and_congr (forall_congr' G.iff_prime) (forall_congr' M.iff_prime)

theorem selected_iff_prime (C : DownwardProviders selectedFamilies)
    (G : OddReconstruction selectedFamilies.grand.nontrivialZero)
    (M : OddReconstruction selectedFamilies.motivic.marked.nontrivialZero) :
    UNIVERSAL_RH selectedUniversal ↔ PrimeTests G ∧ PrimeTests M :=
  canonical_iff_prime selectedFamilies C G M

theorem selected_urh_of_odd_primes (C : DownwardProviders selectedFamilies)
    (G : OddReconstruction selectedFamilies.grand.nontrivialZero)
    (M : OddReconstruction selectedFamilies.motivic.marked.nontrivialZero)
    (ident : G.prime = selectedFamilies.grand.primeStatistic)
    (grand : ∀ i, PrimeBound (G.adapter.data i) (selectedFamilies.grand.primeStatistic i))
    (motivic : PrimeTests M) : UNIVERSAL_RH selectedUniversal := by
  refine (selected_iff_prime C G M).mpr ⟨?_,motivic⟩
  intro i
  rw [ident]
  exact grand i

#print axioms literal_dirichlet_line
#print axioms canonical_iff_grand_motivic
#print axioms testIntegral_tendsto
#print axioms fromAHVRPNT
#print axioms OddReconstruction.iff_prime
#print axioms canonical_iff_prime
#print axioms selected_iff_prime
#print axioms selected_urh_of_odd_primes

end Secondgen.Admission.OddURH

end
