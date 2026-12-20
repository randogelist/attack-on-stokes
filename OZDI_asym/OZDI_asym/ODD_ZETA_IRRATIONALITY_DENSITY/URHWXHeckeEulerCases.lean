import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeEulerTwist
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeLog
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Reflection

/-!
# WX-01. Same-point coverage by local Euler data

Either increase the number of powers compared or stop after the first
two powers and reflect just the remaining left third. The reflected
source may be another object. All coordinate changes preserve the
ordinate and are undone before returning the Grand witness.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel

variable {F : LanglandsFamily} {H : StripLFamily} {f : ℂ → ℂ}

/-- Lifts, lists, and bad primes may all change with the exponent cutoff. -/
def CofinalEuler (F : LanglandsFamily) (f : ℂ → ℂ) : Prop :=
  ∃ᶠ d : ℕ in atTop, Nonempty (EulerLift F f d)

theorem CofinalEuler.transfer (h : CofinalEuler F f) {s : ℂ}
    (hs : InCriticalStrip s) (hz : f s = 0) : ∃ g, F.nontrivialZero g s := by
  have he : ∀ᶠ d : ℕ in atTop, 1 / s.re < (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  unfold CofinalEuler at h
  obtain ⟨d, ⟨M⟩, hd⟩ := (h.and_eventually he).exists
  have hd' := (one_div_pos.mpr hs.1).trans hd
  exact M.transfer hs hz (Nat.cast_pos.mp hd') ((one_div_lt hd' hs.1).mpr hd)

theorem cofinal_euler_cover (h : ∀ L, CofinalEuler F (H.value L)) :
    ZeroCover H.marked (grandMarked F) :=
  fun L _ hz => (h L).transfer hz.1 hz.2

/-- This is stronger than reflection of the real part alone. -/
def MirrorMarks (F : LanglandsFamily) : Prop :=
  ∀ g s, F.nontrivialZero g (WX05.mirror s) → F.nontrivialZero g s

theorem mirror_marks_of_adapter (G : GlobalPLSIAdapter F.nontrivialZero) : MirrorMarks F := by
  intro g s hs
  have hr := (G.analytic g).reflected_zero _ (G.zero_readout g _ hs)
  obtain ⟨w, hw, he⟩ := G.no_extra_zeros g _ hr
  have hw' : s = w := by
    apply Complex.ext
    · have h : -((WX05.mirror s).re - 1/2) = w.re - 1/2 := congrArg Complex.re he
      rw [WX05.mirror_re] at h
      linarith
    · have h := congrArg Complex.im he
      change (WX05.mirror s).im = w.im at h
      exact (WX05.mirror_im s).symm.trans h
  exact hw'.symm ▸ hw

/-- Transfer to the original point for every zero with re s > 1/3.
The remaining marks need exact reflection in the source family. -/
def TwoPowers (H : StripLFamily) (F : LanglandsFamily) (L : H.Object) : Prop :=
  Nonempty (EulerLift F (H.value L) 3) ∧
  ∀ s, InCriticalStrip s → H.value L s = 0 → s.re ≤ 1/3 →
    ∃ K : H.Object, H.value K (WX05.mirror s) = 0

def EulerCases (H : StripLFamily) (F : LanglandsFamily) : Prop :=
  ∀ L : H.Object, CofinalEuler F (H.value L) ∨ TwoPowers H F L

/-- The arithmetic comparison can be omitted for objects whose zeros
are already covered by the primitive translates. -/
def ResidualEuler (H : StripLFamily) (F : LanglandsFamily) : Prop :=
  ∀ L : H.Object, OutsideTwists (H.value L) →
    CofinalEuler F (H.value L) ∨ TwoPowers H F L

private theorem step {L : H.Object}
    (h : CofinalEuler F (H.value L) ∨ TwoPowers H F L)
    {s : ℂ} (hs : InCriticalStrip s) (hz : H.value L s = 0) :
    (∃ g, F.nontrivialZero g s) ∨
      (s.re ≤ 1/3 ∧ ∃ K : H.Object, H.value K (WX05.mirror s) = 0) := by
  rcases h with hc | ⟨⟨M⟩, hr⟩
  · exact .inl (hc.transfer hs hz)
  rcases le_or_gt s.re (1/3) with hl | hgt
  · exact .inr ⟨hl, hr s hs hz hl⟩
  exact .inl (M.transfer hs hz (by decide) (by simpa using hgt))

private theorem finish_mirror (reflectG : MirrorMarks F)
    (h : ∀ (L : H.Object) (s : ℂ), InCriticalStrip s → H.value L s = 0 →
      (∃ g, F.nontrivialZero g s) ∨
        (s.re ≤ 1/3 ∧ ∃ K : H.Object, H.value K (WX05.mirror s) = 0)) :
    ZeroCover H.marked (grandMarked F) := by
  intro L s hs
  rcases h L s hs.1 hs.2 with doneHere | ⟨hl, K, hz⟩
  · exact doneHere
  rcases h K (WX05.mirror s) (WX05.mirror_mem hs.1) hz with ⟨g, hg⟩ | ⟨hr, _⟩
  · exact ⟨g, reflectG g s hg⟩
  rw [WX05.mirror_re] at hr
  linarith

theorem EulerCases.cover (h : EulerCases H F) (reflectG : MirrorMarks F) :
    ZeroCover H.marked (grandMarked F) :=
  finish_mirror reflectG fun L _ hs hz => step (h L) hs hz

theorem ResidualEuler.cover (h : ResidualEuler H F) (reflectG : MirrorMarks F)
    (prim : ZeroCover twistedPrimitiveMarks (grandMarked F)) :
    ZeroCover H.marked (grandMarked F) := by
  apply finish_mirror reflectG
  intro L s hs hz
  by_cases hit : ∃ P, twistedPrimitiveMarks.nontrivialZero P s
  · obtain ⟨P, hp⟩ := hit
    exact .inl (prim P s hp)
  have ho : OutsideTwists (H.value L) :=
    ⟨s, hs, hz, fun d w hw he => hit ((twisted_mark_iff hs).mpr ⟨d, w, hw, he⟩)⟩
  exact step (h L ho) hs hz

theorem selected_cofinal_euler_cover
    (h : ∀ L, CofinalEuler selectedFamilies.grand (selectedFamilies.hecke.value L)) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  cofinal_euler_cover (H := selectedFamilies.hecke) (F := selectedFamilies.grand) h

theorem selected_euler_cover (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (h : EulerCases selectedFamilies.hecke selectedFamilies.grand) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  h.cover (mirror_marks_of_adapter (F := selectedFamilies.grand) G)

theorem selected_residual_euler_cover
    (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (prim : PrimitiveEulerImages selectedFamilies.grand)
    (other : ResidualEuler selectedFamilies.hecke selectedFamilies.grand) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  other.cover (mirror_marks_of_adapter (F := selectedFamilies.grand) G)
    (primitive_euler_cover prim)

#print axioms CofinalEuler.transfer
#print axioms mirror_marks_of_adapter
#print axioms EulerCases.cover
#print axioms ResidualEuler.cover
#print axioms selected_cofinal_euler_cover
#print axioms selected_euler_cover
#print axioms selected_residual_euler_cover

end Secondgen.Admission.OddURH.WX01

end
