import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaceLift
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeEulerCheck
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# WX-01. Number-field place tests for the selected cover

Real values of a fixed completion on an accumulating set of critical-line
points give the exact reflection needed below the comparison threshold.
The completion multiplier is only cancelled on the reflected side.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel
open scoped Topology ComplexConjugate

/-- A constant phase may be included in the multiplier. It must be
fixed before imposing the reality test. -/
structure AxisPhase (V : ℂ → ℂ) where
  factor : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ (factor * V) WX05.strip
  right : ∀ s, InCriticalStrip s → 2/3 ≤ s.re → factor s ≠ 0
  samples : ∃ w ∈ WX05.strip, ∃ᶠ z in 𝓝[≠] w,
    z.re = 1/2 ∧ (factor z * V z).im = 0

namespace AxisPhase

variable {V : ℂ → ℂ} (A : AxisPhase V)

private theorem analytic_mirror {J : ℂ → ℂ} (h : AnalyticOnNhd ℂ J WX05.strip) :
    AnalyticOnNhd ℂ (fun z => conj (J (WX05.mirror z))) WX05.strip := by
  refine DifferentiableOn.analyticOnNhd ?_ WX05.strip_open
  intro z hz
  have hc : DifferentiableAt ℂ (conj ∘ J ∘ conj) (1 - z) :=
    differentiableAt_conj_conj_iff.mpr (h _ (WX05.mirror_mem hz)).differentiableAt
  have hd : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z :=
    (differentiableAt_const 1).sub differentiableAt_id
  exact (hc.comp z hd).differentiableWithinAt

theorem equation {s : ℂ} (hs : InCriticalStrip s) :
    A.factor s * V s = conj (A.factor (WX05.mirror s) * V (WX05.mirror s)) := by
  obtain ⟨w, hw, hr⟩ := A.samples
  refine A.analytic.eqOn_of_preconnected_of_frequently_eq (analytic_mirror A.analytic)
    WX05.strip_preconnected hw ?_ hs
  refine hr.mono ?_
  rintro z ⟨hz, him⟩
  have he : WX05.mirror z = z := by
    apply Complex.ext
    · rw [WX05.mirror_re, hz]
      norm_num
    · exact WX05.mirror_im _
  change A.factor z * V z = conj (A.factor (WX05.mirror z) * V (WX05.mirror z))
  rw [he, Complex.conj_eq_iff_im.mpr him]

include A in
theorem reflect {s : ℂ} (hs : InCriticalStrip s) (hz : V s = 0) (hl : s.re ≤ 1/3) :
    V (WX05.mirror s) = 0 := by
  have he := A.equation hs
  rw [hz, mul_zero] at he
  have hzero : A.factor (WX05.mirror s) * V (WX05.mirror s) = 0 := by
    simpa using congrArg (fun z : ℂ => conj z) he.symm
  exact (mul_eq_zero.mp hzero).resolve_left (A.right _ (WX05.mirror_mem hs)
    (by rw [WX05.mirror_re]; linarith))

end AxisPhase

variable {F : LanglandsFamily} {H : StripLFamily} {f : ℂ → ℂ}

/-- The field, the standard, its factor and its labelled list are
chosen per Hecke object, before any zero is specified. -/
def PlaceImage (F : LanglandsFamily) (f : ℂ → ℂ) : Prop :=
  ∃ (K : Type) (k : Field K) (nf : @NumberField K k)
    (T : @PlaceTest F f K k nf), Nonempty (AxisPhase T.source.value)

theorem PlaceImage.twoPowers {L : H.Object} (h : PlaceImage F (H.value L)) :
    TwoPowers H F L := by
  obtain ⟨K, k, nf, T, ⟨A⟩⟩ := h
  let _ : Field K := k
  let _ : NumberField K := nf
  refine ⟨⟨T.lift⟩, fun s hs hz hl => ⟨L, ?_⟩⟩
  exact (T.omissions.zero_iff (WX05.mirror_mem hs)).mpr
    (A.reflect hs ((T.omissions.zero_iff hs).mp hz) hl)

def ResidualPlaces (H : StripLFamily) (F : LanglandsFamily) : Prop :=
  ∀ L : H.Object, OutsideTwists (H.value L) →
    CofinalEuler F (H.value L) ∨ PlaceImage F (H.value L)

theorem ResidualPlaces.euler (h : ResidualPlaces H F) : ResidualEuler H F :=
  fun L hL => (h L hL).imp_right (PlaceImage.twoPowers (H := H) (L := L))

theorem selected_place_cover (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (h : ∀ L, PlaceImage selectedFamilies.grand (selectedFamilies.hecke.value L)) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  selected_euler_cover G fun L =>
    .inr (PlaceImage.twoPowers (H := selectedFamilies.hecke) (L := L) (h L))

section Selected

variable (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (prim : PrimitiveEulerImages selectedFamilies.grand)
    (other : ResidualPlaces selectedFamilies.hecke selectedFamilies.grand)

include G prim other

theorem selected_residual_place_cover :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  selected_residual_euler_cover G prim other.euler

theorem selected_place_orders
    (labels : CharacterPlaces selectedFamilies.hecke)
    (boxes : WX02.Tower.ResidualBoxes selectedFamilies.hecke)
    (M : WX03.DirichletModel selectedFamilies.finiteHecke)
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  selected_euler_orders G prim other.euler labels boxes M GI orders

end Selected

#check @PlaceStandard.dedekind
#check @PlaceTest.transfer
#print axioms AxisPhase.equation
#print axioms AxisPhase.reflect
#print axioms PlaceImage.twoPowers
#print axioms selected_place_cover
#print axioms selected_residual_place_cover
#print axioms selected_place_orders

end Secondgen.Admission.OddURH.WX01

end
