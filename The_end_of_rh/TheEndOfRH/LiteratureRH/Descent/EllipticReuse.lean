import TheEndOfRH.LiteratureRH.Descent.ProviderRH11
import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.EllipticReuse
open LanglandsAssembly

/-- Literal curve completions appear in the represented family. No zero condition. -/
def Represents (G : CompletedFamily) : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ (L : G.Object) (f : ℂ → ℂ), G.weight L = 1 ∧
      (∀ s, G.regular L s) ∧ IsEllipticCompletion E f (G.value L)

variable {U : UniversalCompletedLFamily} {G : CompletedFamily}

theorem provider (r : Represents G) (C : CompletedCover U G) : EllipticCover U := by
  apply (ProviderRH11.provider_iff U).mpr
  intro E hE
  obtain ⟨L, f, hw, hr, h⟩ := r E hE
  refine ⟨f, G.value L, h, ?_⟩
  intro s hz
  have hc := C.cover L s (hr s) hz
  rw [hw] at hc
  exact hc

theorem literal (r : Represents G) (h : G.ZeroLine) : CX_RH11 := by
  intro E hE
  obtain ⟨L, f, hw, hr, a⟩ := r E hE
  refine ⟨⟨f, G.value L, a⟩, ?_⟩
  intro g b hb s hz
  have hs := h.2 L s (hr s) (ProviderRH11.transfer hb a s hz)
  rw [hw] at hs
  linarith

def FirstPower (S : SymmetricPowerFamily) : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ (L : S.completed.Object) (f : ℂ → ℂ), S.exponent L = 1 ∧
      (∀ s, S.completed.regular L s) ∧ IsEllipticCompletion E f (S.completed.value L)

theorem represents_first {S : SymmetricPowerFamily} (p : FirstPower S) :
    Represents S.completed := by
  intro E hE
  obtain ⟨L, f, he, hr, hc⟩ := p E hE
  exact ⟨L, f, by rw [S.weight_eq L, he, Nat.cast_one], hr, hc⟩

theorem from12 {S : SymmetricPowerFamily} (p : FirstPower S) (h : CX_RH12 S) :
    CX_RH11 := literal (represents_first p) h

theorem from13 (p : Represents G) (h : CX_RH13 G) : CX_RH11 :=
  literal p h.2

#print axioms provider
#print axioms from12
#print axioms from13
end TheEndOfRH.LiteratureRH.Descent.EllipticReuse
