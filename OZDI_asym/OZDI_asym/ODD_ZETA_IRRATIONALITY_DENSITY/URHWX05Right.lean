import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Standard
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Growth

/-!
# WX-05. The right-half-plane route on the selected family

StandardData derives both the analytic completion and its growth.
The generic RightData interface also accepts other kinds of factors.
For the image route alone an equation on the strip suffices.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

variable {H : StripLFamily} {m : H.Object} {ω : ℂ}

def RightData.toGrowth (B : RightData H m) (h : B.Samples ω)
    (ho : ∃ k : ℕ, B.Outer k) (hb : B.HalfBand) : GrowthData H m where
  completed := B.completion h
  arithmetic := B.arithmetic
  growth := by
    obtain ⟨k, hk⟩ := ho
    exact B.growth h hk hb

structure RightInput (H : StripLFamily) (m : H.Object) where
  standard : StandardData H m
  ω : ℂ
  samples : SampleEquation standard.Λ ω
  band : BandGrowth standard.Λ

def RightInput.toGrowth (W : RightInput H m) : GrowthData H m :=
  ⟨W.standard.data.completion (W.standard.corrected_samples W.samples),
    W.standard.arithmetic, W.standard.circle W.samples W.band⟩

def ResidualRight :=
  ∀ m : Motivic.Object, Nonempty (Mark Motivic m) → RightInput Motivic m

def supplyOfRight (R : ResidualRight) : ResidualModels :=
  supplyOfGrowth (fun m h => (R m h).toGrowth)

def selected_readout_of_right (R : ResidualRight) :
    ∀ m, AxisReadout (Motivic.marked.nontrivialZero m) (bM m)
      (fM (supplyOfRight R) m) (aM (supplyOfRight R) m) :=
  selected_motivic_readout (supplyOfRight R)

/-- For WX-I05 alone, the sample equation may be for any strip match.
No boundary orders, Euler coefficients or growth estimate are used. -/
theorem selected_reflection_of_samples
    (r : ∀ m : Motivic.Object, Nonempty (Mark Motivic m) →
      ∃ (J : ℂ → ℂ) (ω : ℂ), Nonempty (StripMatch Motivic m J) ∧ SampleEquation J ω) :
    ∀ m, ReflectLeft (Motivic.marked.nontrivialZero m) := by
  intro m s hs hl
  obtain ⟨J, c, ⟨M⟩, h⟩ := r m ⟨⟨s, hs⟩⟩
  exact M.reflect_of_samples h s hs hl

end Secondgen.Admission.OddURH.WX05

end
