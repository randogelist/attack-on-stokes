import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClearing
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Orders

/-!
# WX-02. Two tests for the original selected family

A cofinal diagonal handles the primitive marks. For each remaining
source and box one may add one factorial level before taking refinements.
The alternative formulation lets a supplier choose between a finite
coefficient criterion for a whole field and the box tests.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Tower

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

theorem diagonal_family : Diagonal family := (diagonal_iff family).mpr character_cover

theorem stage_captured (n : ℕ) : Captured (stage n) := ⟨n, fun _ _ h => h⟩

def ResidualBoxes (H : StripLFamily) : Prop :=
  ∀ d : LiteralDedekindValue, ¬ Captured d → BoxTest H d

theorem remainder_iff_residual (H : StripLFamily) : Remainder H ↔ ResidualBoxes H := by
  refine ⟨fun h d _ => h d, fun h d => ?_⟩
  by_cases hd : Captured d
  · exact hd.boxTest H
  · exact h d hd

theorem reduced_iff (H : StripLFamily) :
    ZeroCover (dedekindMarked literalDedekindFamily) H.marked ↔
      Diagonal H ∧ ResidualBoxes H := by
  rw [split_iff H, remainder_iff_residual H]

/-- A positive alternative to asking whether a function is captured.
Quantify only over continuations that are given. -/
def Checks (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (D : DedekindContinuation K),
    (∃ (A B : ℂ → ℂ) (a b : ℕ → ℂ), CharacterProduct A ∧
      DifferentiableOn ℂ B ({1}ᶜ : Set ℂ) ∧ Expansion A a ∧ Expansion B b ∧
      WX01.FiniteSample.Passes (difference K a b)) ∨ BoxTest H D.toLiteralValue

theorem checks_iff (H : StripLFamily) : Checks H ↔ ResidualBoxes H := by
  rw [← remainder_iff_residual H]
  constructor
  · intro h d
    obtain ⟨K, f, nf, D, he⟩ := d.property
    let _ : Field K := f
    let _ : NumberField K := nf
    have hd : D.toLiteralValue = d := Subtype.ext he
    rw [← hd]
    rcases h K D with ⟨A, B, a, b, hA, hB, ha, hb, ht⟩ | hbox
    · exact (captured_of_finite D hA hB ha hb ht).boxTest H
    · exact hbox
  · intro h K _ _ D
    exact .inr (h D.toLiteralValue)

theorem selected_reduced_h2 (hχ : Diagonal selectedFamilies.hecke)
    (hr : ResidualBoxes selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  (reduced_iff selectedFamilies.hecke).mpr ⟨hχ, hr⟩

theorem selected_checks_h2 (hχ : Diagonal selectedFamilies.hecke)
    (hc : Checks selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  selected_reduced_h2 hχ ((checks_iff _).mp hc)

def selected_reduced_providers
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (hχ : Diagonal selectedFamilies.hecke)
    (hr : ResidualBoxes selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies where
  hecke := h1
  dedekind := selected_reduced_h2 hχ hr
  classField := h3

theorem selected_reduced_root
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (hχ : Diagonal selectedFamilies.hecke)
    (hr : ResidualBoxes selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 (selected_reduced_h2 hχ hr) h3 h4 h5 h6 h7

/-- The selected finite family still needs WX-03 outside the complete
levels. The Grand image and the motivic order inputs are unchanged. -/
theorem selected_shared_of_orders
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (hχ : Diagonal selectedFamilies.hecke)
    (hr : ResidualBoxes selectedFamilies.hecke)
    (lists : WX03.OutsideLevels selectedFamilies.finiteHecke)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders
    (selected_reduced_providers h1 hχ hr (WX03.remainingProduct lists)) rhoG GI orders

#check @selected_reduced_h2
#check @selected_checks_h2
#check @selected_reduced_providers
#check @selected_reduced_root
#check @selected_shared_of_orders
#print axioms diagonal_family
#print axioms stage_captured
#print axioms reduced_iff
#print axioms checks_iff
#print axioms selected_reduced_h2
#print axioms selected_checks_h2
#print axioms selected_reduced_providers
#print axioms selected_reduced_root
#print axioms selected_shared_of_orders

end Secondgen.Admission.OddURH.WX02.Tower

end
