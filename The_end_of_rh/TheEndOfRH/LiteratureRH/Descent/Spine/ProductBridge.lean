import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProductBridge
open LanglandsAssembly CanonicalProviders

def shift (G : CompletedFamily) (L : G.Object) (s : ℂ) : ℂ :=
  s - ((G.weight L / 2 : ℝ) : ℂ)

/-- Clear denominators without dividing at a zero. The nonvanishing
multiplier sits on the factor side of the identity. -/
structure Data (H : StripLFamily) (G : CompletedFamily) where
  witness : G.Object
  count : G.Object → ℕ
  factor : (L : G.Object) → Fin (count L) → H.Object
  multiplier : G.Object → ℂ → ℂ
  denominator : G.Object → ℂ → ℂ
  outside : ∀ L s, G.regular L s → ¬ InCriticalStrip (shift G L s) → G.value L s ≠ 0
  unit : ∀ L s, G.regular L s → InCriticalStrip (shift G L s) → multiplier L s ≠ 0
  identity : ∀ L s, G.regular L s → InCriticalStrip (shift G L s) →
    multiplier L s * (∏ i : Fin (count L), H.value (factor L i) (shift G L s)) =
      G.value L s * denominator L s

variable {H : StripLFamily} {G : CompletedFamily} {U : UniversalCompletedLFamily}

theorem support (P : Data H G) (L : G.Object) (s : ℂ)
    (hr : G.regular L s) (hz : G.value L s = 0) :
    ∃ T : H.Object, H.marked.nontrivialZero T (shift G L s) := by
  have hs : InCriticalStrip (shift G L s) := by
    by_contra hn
    exact P.outside L s hr hn hz
  have he := P.identity L s hr hs
  rw [hz, zero_mul] at he
  have hp := (mul_eq_zero.mp he).resolve_left (P.unit L s hr hs)
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨P.factor L i, (show InCriticalStrip (shift G L s) ∧
    H.value (P.factor L i) (shift G L s) = 0 from ⟨hs, hi⟩)⟩

theorem cover (P : Data H G) (C : ZeroCover H.marked U) : CompletedCover U G := by
  refine ⟨⟨P.witness⟩, ?_⟩
  intro L s hr hz
  obtain ⟨T, ht⟩ := support P L s hr hz
  exact C T (shift G L s) ht

theorem unitary (P : Data H G) (C : ZeroCover H.marked U)
    (hw : ∀ L, G.weight L = 0) : UnitaryCover U G :=
  ⟨cover P C, hw⟩

theorem motivic (F : RHFamilyData) (P : Data F.motivic G) :
    CompletedCover (root F) G :=
  cover P (canonicalMotivicCover literalDirichletFamily F)

theorem hecke (F : RHFamilyData) (P : Data F.hecke G) :
    CompletedCover (root F) G :=
  cover P (canonicalGeneralHeckeCover literalDirichletFamily F)

#print axioms support
#print axioms cover
end TheEndOfRH.LiteratureRH.Descent.ProductBridge
