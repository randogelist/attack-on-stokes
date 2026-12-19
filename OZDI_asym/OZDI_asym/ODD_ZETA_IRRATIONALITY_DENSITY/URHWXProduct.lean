import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBTier
import FiniteHeckeGRH.FromDedekind

/-!
# Arithmetic constructions for the three coverage inputs

The Dedekind reading below evaluates the given analytic continuation
even away from the image of the extension map.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel

/-- It suffices that each product is a literal Dedekind value. -/
def productOfLiteralFactors (H : StripLFamily)
    (supply : ∀ L : H.Object, ∃ n : ℕ, ∃ f : Fin n → H.Object,
      (∃ i, f i = L) ∧ IsDedekindValue (fun s => ∏ i, H.value (f i) s)) :
    FiniteHeckeDedekindProduct literalDedekindFamily H := by
  choose n f h using supply
  exact {
    extension := fun L => ⟨fun s => ∏ i, H.value (f L i) s, (h L).2⟩
    dedekindValue := fun d => d.val
    count := n
    factor := f
    contains := fun L => (h L).1
    product_identity := fun _ _ _ => rfl
    zero_readout := fun _ _ hs hz => ⟨hs, hz⟩
  }

/-- WX-03 construction from half-plane Euler identities.
Every choice of field and factor list precedes the choice of a zero. -/
def productOfEuler (H : StripLFamily) (hol : HeckePuncturedHolomorphy H)
    (fac : HeckeEulerFactorizationSupply H) :
    FiniteHeckeDedekindProduct literalDedekindFamily H := by
  apply productOfLiteralFactors
  intro L
  obtain ⟨K, f, nf, ⟨P⟩⟩ := fac L
  let _ : Field K := f
  let _ : NumberField K := nf
  exact ⟨P.count, P.factors, P.contains, (P.continuation hol).toLiteralValue.property⟩

theorem productOfEuler_value (H : StripLFamily) (hol : HeckePuncturedHolomorphy H)
    (fac : HeckeEulerFactorizationSupply H) (d : LiteralDedekindValue) :
    (productOfEuler H hol fac).dedekindValue d = d.val := rfl

/-- WX-02 only needs the trivial character for fields already represented. -/
def TrivialHeckeValues (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ L : H.Object, DifferentiableOn ℂ (H.value L) ({1}ᶜ : Set ℂ) ∧
      ∀ s : ℂ, 1 < s.re → H.value L s = NumberField.dedekindZeta K s

theorem literalCoverOfTrivialValues {H : StripLFamily} (h : TrivialHeckeValues H) :
    ZeroCover (dedekindMarked literalDedekindFamily) H.marked := by
  intro d ρ hz
  change LiteralDedekindValue at d
  change InCriticalStrip ρ ∧ d.val ρ = 0 at hz
  obtain ⟨K, f, nf, D, hd⟩ := d.property
  let _ : Field K := f
  let _ : NumberField K := nf
  obtain ⟨L, hL, he⟩ := h K ⟨D⟩
  let T : DedekindContinuation K := ⟨H.value L, hL, he⟩
  refine ⟨L, hz.1, ?_⟩
  exact (T.eq_of_strip D hz.1).trans ((congrFun hd ρ).trans hz.2)

/-- WX-01 only uses the no-extra-zeros half of a Grand completion.
The multiplier may vanish and can depend on the evaluation point. -/
theorem heckeCoverOfCompletion {H : StripLFamily} {F : LanglandsFamily}
    (G : GlobalPLSIAdapter F.nontrivialZero)
    (matchL : ∀ L : H.Object, ∃ g : F.Datum, ∀ ρ : ℂ, InCriticalStrip ρ →
      ∃ u : ℂ, (G.data g).F (PoissonLelong.center ρ) = u * H.value L ρ) :
    ZeroCover H.marked (grandMarked F) := by
  intro L ρ hz
  change InCriticalStrip ρ ∧ H.value L ρ = 0 at hz
  obtain ⟨g, h⟩ := matchL L
  obtain ⟨u, hu⟩ := h ρ hz.1
  rw [hz.2, mul_zero] at hu
  obtain ⟨s, hs, he⟩ := G.no_extra_zeros g _ hu
  have hrs : ρ = s := by
    apply Complex.ext
    · have hre : ρ.re - (1:ℝ)/2 = s.re - (1:ℝ)/2 := congrArg Complex.re he
      linarith
    · have him := congrArg Complex.im he
      exact him
  subst s
  exact ⟨g, hs⟩

/-- Combine the three constructions on the same represented family. -/
def providersOfArithmetic (F : RHFamilyData)
    (G : GlobalPLSIAdapter F.grand.nontrivialZero)
    (matchL : ∀ L : F.hecke.Object, ∃ g : F.grand.Datum, ∀ ρ : ℂ, InCriticalStrip ρ →
      ∃ u : ℂ, (G.data g).F (PoissonLelong.center ρ) = u * F.hecke.value L ρ)
    (triv : TrivialHeckeValues F.hecke)
    (hol : HeckePuncturedHolomorphy F.finiteHecke)
    (fac : HeckeEulerFactorizationSupply F.finiteHecke) :
    DownwardProviders F where
  hecke := heckeCoverOfCompletion G matchL
  dedekind := literalCoverOfTrivialValues triv
  classField := productOfEuler F.finiteHecke hol fac

#print axioms productOfLiteralFactors
#print axioms productOfEuler
#print axioms productOfEuler_value
#print axioms literalCoverOfTrivialValues
#print axioms heckeCoverOfCompletion
#print axioms providersOfArithmetic

end Secondgen.Admission.OddURH

end
