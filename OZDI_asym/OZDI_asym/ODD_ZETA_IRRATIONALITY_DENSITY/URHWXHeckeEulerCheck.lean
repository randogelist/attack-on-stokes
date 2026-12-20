import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeEulerCases
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePrimeScope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindSplit
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03ConductorCheck

/-!
# Selected applications of the WX-01 prime comparisons

The same primitive Euler computation at shift zero is available for
the WX-02 cyclotomic levels. The selected Hecke labels there are an
additional input. No identification of the two targets is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel

/-- For WX-02 only the untwisted primitive values are needed. -/
def CharacterPlaces (H : StripLFamily) : Prop :=
  ∀ d : PrimitiveDirichletFactor, ∃ (L : H.Object) (V : EulerBranch),
    OmitsFactors (H.value L) V.value ∧ LinearEuler V.coeff ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → d.character p = V.coeff p

theorem CharacterPlaces.diagonal {H : StripLFamily} (h : CharacterPlaces H) :
    WX02.Tower.Diagonal H := by
  apply (WX02.Tower.diagonal_iff H).mpr
  intro d s hz
  change PrimitiveDirichletFactor at d
  change InCriticalStrip s ∧ d.value s = 0 at hz
  let T : DirichletTwist := ⟨d.modulus, d.nonzero, d.character, 0⟩
  obtain ⟨L, V, ho, hv, hagree⟩ := h d
  have he : ∀ᶠ p : ℕ in atTop, p.Prime → T.branch.coeff p = V.coeff p := by
    filter_upwards [hagree] with p hp
    intro hprime
    refine (T.coeff_prime hprime).trans ?_
    simpa [DirichletTwist.localValue, T] using hp hprime
  refine ⟨L, hz.1, (ho.zero_iff hz.1).mpr
    ((T.branch.zero_iff_of_primes V T.linear hv he hz.1).mp ?_)⟩
  change d.value (twistPoint 0 s) = 0
  simpa [twistPoint] using hz.2

section Selected

variable (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (prim : PrimitiveEulerImages selectedFamilies.grand)
    (other : ResidualEuler selectedFamilies.hecke selectedFamilies.grand)
    (labels : CharacterPlaces selectedFamilies.hecke)
    (boxes : WX02.Tower.ResidualBoxes selectedFamilies.hecke)

include G prim other labels boxes

theorem selected_euler_dedekind_cover :
    ZeroCover (dedekindMarked literalDedekindFamily) (grandMarked selectedFamilies.grand) :=
  (WX02.Tower.selected_reduced_h2 labels.diagonal boxes).trans
    (selected_residual_euler_cover G prim other)

def selected_euler_providers
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies :=
  WX02.Tower.selected_reduced_providers (selected_residual_euler_cover G prim other)
    labels.diagonal boxes h3

theorem selected_euler_root
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  WX02.Tower.selected_reduced_root (selected_residual_euler_cover G prim other)
    labels.diagonal boxes h3 h4 h5 h6 h7

/-- Use the individual-label product only at the type of the current
coverage record. The Grand image and signed orders are still inputs. -/
theorem selected_euler_orders
    (M : WX03.DirichletModel selectedFamilies.finiteHecke)
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders
    (selected_euler_providers G prim other labels boxes (WX03.selected_record M))
    (fun g => (divisorOfPLSI G g).reflectLeft) GI orders

end Selected

#check @selected_cofinal_euler_cover
#check @selected_euler_cover
#check @selected_residual_euler_cover
#print axioms CharacterPlaces.diagonal
#print axioms selected_euler_dedekind_cover
#print axioms selected_euler_providers
#print axioms selected_euler_root
#print axioms selected_euler_orders

end Secondgen.Admission.OddURH.WX01

end
