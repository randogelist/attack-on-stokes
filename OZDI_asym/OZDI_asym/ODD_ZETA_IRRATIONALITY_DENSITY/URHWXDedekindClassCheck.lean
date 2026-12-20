import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassApprox
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Rational
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Orders

/-!
# WX-02. Class series on the selected carrier

The first route accepts independent standard continuations. The second
tests the coefficients fixed by the WX-01 lifts themselves and obtains
the two covers together. All selected inputs remain hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel

theorem selected_class_h2 (h : Supply selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  h.cover

/-- No class character has to be named in the ideal-weight input. -/
theorem selected_weights_h2
    (h : ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
      ∃ (r : Row selectedFamilies.hecke) (w : IntegralIdeal K →* ℂ),
        Principal w ∧ Same r.coeff (byNorm w) ∧ (NumberField.classNumber K = 1 ∨ Pass K r.coeff)) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked := by
  apply selected_class_h2
  intro K f nf hK
  obtain ⟨r, w, hw, hc, hp⟩ := h K hK
  have ha := (member_iff_weights K r.coeff).mpr ⟨w, hw, hc⟩
  exact ⟨r, ha, hp.elim (fun h1 => pass_of_classNumber_one h1 ha) id⟩

theorem selected_packet_h2 (h : Packets selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  selected_class_h2 ((packets_iff _).mp h)

theorem selected_list_h2 (h : Lists selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  selected_class_h2 ((lists_iff _).mp h)

def selected_class_providers
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : Supply selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies where
  hecke := h1
  dedekind := selected_class_h2 h
  classField := h3

theorem selected_class_root
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : Supply selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 (selected_class_h2 h) h3 h4 h5 h6 h7

/-- For each represented field, one of the standards already chosen by
WX-01 admits arbitrarily accurate class fits and passes the cutoff. -/
def Shared {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    (S : WX01.SampledLifts selectedFamilies.hecke selectedFamilies.grand G) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ L, Approx K (S.liftL L).coeff ∧ Pass K (S.liftL L).coeff

section WithLifts

variable (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (S : WX01.SampledLifts selectedFamilies.hecke selectedFamilies.grand G)

include G S

theorem shared_products (h : Shared S) : S.Products := by
  intro K f nf hK
  obtain ⟨L, hL⟩ := h K hK
  obtain ⟨ha, ht⟩ := (checked_iff K _).mpr ((approx_iff K _).mp hL)
  exact ⟨1, Nat.zero_lt_one, fun _ => L, singleton_test ha ht⟩

theorem selected_shared_of_classes (h : Shared S)
    (lists : WX03.OutsideLevels selectedFamilies.finiteHecke)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders
    (WX01.selected_finite_providers G S (shared_products G S h)
      (WX03.remainingProduct lists)) rhoG GI orders

end WithLifts

#check @selected_class_h2
#check @selected_weights_h2
#check @selected_packet_h2
#check @selected_list_h2
#check @selected_class_providers
#check @selected_class_root
#check @shared_products
#check @selected_shared_of_classes
#print axioms selected_class_h2
#print axioms selected_weights_h2
#print axioms selected_packet_h2
#print axioms selected_list_h2
#print axioms selected_class_providers
#print axioms selected_class_root
#print axioms shared_products
#print axioms selected_shared_of_classes

end Secondgen.Admission.OddURH.WX02.ClassTest

end
