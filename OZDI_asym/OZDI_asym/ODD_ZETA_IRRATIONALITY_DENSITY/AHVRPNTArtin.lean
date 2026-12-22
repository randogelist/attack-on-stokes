import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTOrders
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTTest

/-! Artin regularity via a signed AHVRPNT test for each irreducible
object. A packet of Dirichlet factors and an actual realization are
required. Neither the realization nor the cancellation bound is assumed
available for a general nonabelian Artin family. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTArtin
open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent
open scoped CompactlySupported
open ProviderRH08 DirichletAllLevels AHVRPNTOrders AHVRPNTTest AHVRPNTAtoms
variable {F : RHFamilyData} {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}

def Pass (D : Realization F A B) (P : BrauerGermFactorization allLevels B) (r : Readout) : Prop :=
  ∀ L, A.irreducibleNontrivial L →
    Test (factors D.readout P (D.index L)) (P.exponent (D.readout.embed (D.index L))) r

theorem packet (D : Realization F A B) (P : BrauerGermFactorization allLevels B)
    {r : Readout} (h : ∀ L, A.irreducibleNontrivial L →
      Reconstruct (factors D.readout P (D.index L)) r) :
    CX_RH07 F.artin ∧ (CX_RH08 A ↔ Pass D P r) := by
  refine ⟨AHVRPNTOrders.line D P, ?_⟩
  rw [regular_iff D P]
  exact ⟨fun hp L hL => (criterion _ (P.exponent (D.readout.embed (D.index L))) (h L hL)).mp (hp L hL),
    fun hp L hL => (criterion _ (P.exponent (D.readout.embed (D.index L))) (h L hL)).mpr (hp L hL)⟩

theorem both (D : Realization F A B) (P : BrauerGermFactorization allLevels B)
    (h : AHVR.ArithmeticHilbertVectorResolvent) :
    CX_RH07 F.artin ∧ (CX_RH08 A ↔ Pass D P sharp) ∧ (CX_RH08 A ↔ Pass D P moments) :=
  ⟨AHVRPNTOrders.line D P,
    (packet D P (r := sharp) (fun _ _ => sharp_limit _ h)).2,
    (packet D P (r := moments) (fun _ _ => moments_limit _ h)).2⟩

theorem persistent_deficit (D : Realization F A B) (P : BrauerGermFactorization allLevels B)
    {r : Readout} (h : ∀ L, A.irreducibleNontrivial L →
      Reconstruct (factors D.readout P (D.index L)) r) (bad : ¬ CX_RH08 A) :
    ∃ L, A.irreducibleNontrivial L ∧ ∃ f : C_c(ℝ, ℝ), (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ᶠ X in Filter.atTop, sample (factors D.readout P (D.index L))
        (P.exponent (D.readout.embed (D.index L))) r f X ≤ -(1:ℝ)/2 := by
  have hn := mt (packet D P h).2.mpr bad
  unfold Pass at hn
  obtain ⟨L, hn⟩ := not_forall.mp hn
  obtain ⟨hL, hf⟩ := Classical.not_imp.mp hn
  unfold Test at hf
  obtain ⟨f, hf⟩ := not_forall.mp hf
  obtain ⟨hb, hbad⟩ := Classical.not_imp.mp hf
  exact ⟨L,hL,f,hb,(not_frequently.mp hbad).mono (fun _ hx => le_of_not_gt hx)⟩

#print axioms packet
#print axioms both
#print axioms persistent_deficit
end Secondgen.Admission.OddURH.AHVRPNTArtin
