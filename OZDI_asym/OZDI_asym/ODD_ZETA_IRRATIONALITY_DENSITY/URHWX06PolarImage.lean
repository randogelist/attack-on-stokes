import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Normalization
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06ProbeImage
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Orders

/-!
# WX-06. Direct and energy routes for finite pole lists

Use the continued product to exclude a transferred strip zero. The
prime-Laguerre identity and moment are only needed on the separate
route returning the native GrandImage record.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology
open LanglandsAssembly.GrandRHPoleRegularization
open TheEndOfRH TheEndOfRH.RHAxioms

variable {S : AutomorphicData} {d : S.Datum} {I : Set S.Datum}

def FinitePoleTest (S : AutomorphicData) (d : S.Datum) : Prop :=
  ∃ B : PoleList, PoleGerm S d B ∧ LocalLogLaw S d ∧ TwoReadings (polarError S d B)

theorem TwoReadings.squareRoot {E : ℕ → ℂ} (h : TwoReadings E) (h0 : E 0 = 0) :
    SquareRootError E :=
  squareRootError_of_readings probeVariation h0 h.1 h.2

theorem FinitePoleTest.disk_nonzero (h : FinitePoleTest S d)
    (C : CayleyHolomorphicContinuation S) :
    ∀ w : ℂ, ‖w‖ < 1 → C.regularized d w ≠ 0 := by
  obtain ⟨B, hp, law, test⟩ := h
  have he := test.squareRoot (polarError_zero S d B)
  exact (hp.mellin law C he).disk_nonzero he (C.analytic d) (C.centerNonzero d)

theorem FinitePoleTest.no_right (h : FinitePoleTest S d)
    (C : CayleyHolomorphicContinuation S) {t : ℂ} (ht : NontrivialZero S d t) :
    ¬ 1/2 < t.re := by
  intro hr
  obtain ⟨w, hw, hz⟩ := continuation_rightZeroReadout S C d t ht hr
  exact h.disk_nonzero C w hw hz

def PolarImage (S : AutomorphicData) (I : Set S.Datum) : Prop :=
  ∀ d ∈ residualImage S I, FinitePoleTest S d

theorem PolarImage.probes (h : PolarImage S I) (P : PrimeCayleyContinuationInputs S) :
    ResidualProbes P I TwoReadings := by
  intro d hd
  obtain ⟨B, hp, law, test⟩ := h d hd
  have he := test.squareRoot (polarError_zero S d B)
  exact ⟨B.mainTerm, B.main_zero, B.main_one, hp.mellin law P.continuation he, test⟩

def GrandImage.of_poles (P : PrimeCayleyContinuationInputs S)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (h : PolarImage S I) : GrandImage :=
  GrandImage.of_probes P I image (h.probes P)

variable (C : CayleyHolomorphicContinuation S)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (test : PolarImage S I)

include C image test

theorem selected_no_right_of_poles (g : selectedFamilies.grand.Datum)
    (s : ℂ) (hs : selectedFamilies.grand.nontrivialZero g s) : ¬ 1/2 < s.re := by
  intro hr
  obtain ⟨d, hd, t, ht, ht'⟩ := restrict_image (image g) s hs hr
  exact (test d hd).no_right C ht ht'

theorem selected_grand_sparse_of_poles
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g)) :
    ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1 :=
  fun g => (h4 g).sparse_iff_no_right.mpr (selected_no_right_of_poles C image test g)

theorem selected_urh_of_poles (down : DownwardProviders selectedFamilies)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal := by
  have grand : ∀ g s, selectedFamilies.grand.nontrivialZero g s → s.re = (1:ℝ)/2 :=
    fun g => (rhoG g).iff_no_right.mpr (selected_no_right_of_poles C image test g)
  exact (selected_iff_grand_motivic down).mpr ⟨grand, motivic_of_orders down grand orders⟩

end Secondgen.Admission.OddURH.WX06

end
