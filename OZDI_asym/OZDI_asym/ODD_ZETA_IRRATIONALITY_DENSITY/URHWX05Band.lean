import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Exterior
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# WX-05. A bound on one half of the vertical band suffices

The open band is −1 < Re s < 2. At high ordinates no zero of the
denominator remains, so the estimate can use the plain quotient.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology ComplexConjugate

def openBand : Set ℂ := Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2

def bandWeight (s : ℂ) : ℂ := (s + 2) * (3 - s)

theorem weight_mirror (s : ℂ) : ‖bandWeight (mirror s)‖ = ‖bandWeight s‖ := by
  have he : bandWeight (mirror s) = conj (bandWeight s) := by
    simp only [bandWeight, mirror, map_mul, map_add, map_sub, map_one, map_ofNat]
    ring
  rw [he, Complex.norm_conj]

theorem weight_lower {s : ℂ} (ha : -1 ≤ s.re) (hb : s.re ≤ 2) :
    1 ≤ ‖s + 2‖ ∧ ‖s + 2‖ ≤ ‖bandWeight s‖ := by
  have ha' := Complex.re_le_norm (s + 2)
  have hb' := Complex.re_le_norm (3 - s)
  norm_num at ha' hb'
  rw [bandWeight, norm_mul]
  exact ⟨by linarith, le_mul_of_one_le_right (norm_nonneg _) (by linarith)⟩

theorem weight_one {s : ℂ} (ha : -1 ≤ s.re) (hb : s.re ≤ 2) : 1 ≤ ‖bandWeight s‖ :=
  (weight_lower ha hb).1.trans (weight_lower ha hb).2

theorem closure_band {s : ℂ} (hs : s ∈ closure openBand) : -1 ≤ s.re ∧ s.re ≤ 2 := by
  have hc : IsClosed (Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2) :=
    isClosed_Icc.preimage Complex.continuous_re
  exact closure_minimal (show openBand ⊆ Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2 from
    fun _ hz => ⟨hz.1.le, hz.2.le⟩) hc hs

/-- Finite log growth with arbitrary degree, just for large heights. -/
def BandBound (f : ℂ → ℂ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), ∀ᶠ T : ℝ in atTop, ∀ s ∈ openBand, |s.im| = T →
    ‖f s‖ ≤ Real.exp (C * T ^ d)

def BandGrowth (f : ℂ → ℂ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, |s.im| = T →
    1/2 ≤ s.re → s.re < 2 → ‖f s‖ ≤ Real.exp (C * T ^ d)

namespace RightData

variable {H : StripLFamily} {m : H.Object} (B : RightData H m) {ω : ℂ} {k : ℕ}

def HalfBand : Prop := BandGrowth B.raw

theorem band_bound (h : B.Samples ω) (hb : B.HalfBand) : BandBound (B.glue ω) := by
  obtain ⟨C, d, he⟩ := hb
  refine ⟨C, d, ?_⟩
  filter_upwards [he, B.den_high] with T ht hn s hs hi
  have hd (z : ℂ) (hz : |z.im| = T) (ha : 1/2 ≤ z.re) (hb : z.re < 2) :
      ‖B.glue ω z‖ ≤ Real.exp (C * T ^ d) := by
    have hp : 0 < z.re := by linarith
    rw [B.glue_right hp, B.right_eq hp (hn z hz)]
    exact ht z hz ha hb
  rcases le_or_gt (1/2 : ℝ) s.re with hr | hr
  · exact hd s hi hr hs.2
  · rw [← B.mirror_norm h s]
    exact hd (mirror s) (by rwa [mirror_im]) (by rw [mirror_re]; linarith)
      (by rw [mirror_re]; linarith [hs.1])

theorem edge_weight (h : B.Samples ω) (ho : B.Outer k) {s : ℂ}
    (hs : s.re = -1 ∨ s.re = 2) :
    ‖B.glue ω s‖ ≤ Real.exp B.total * ‖bandWeight s‖ ^ (2*k) := by
  have he (z : ℂ) (hz : z.re = 2) :
      ‖B.glue ω z‖ ≤ Real.exp B.total * ‖bandWeight z‖ ^ (2*k) :=
    (B.edge ho hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (weight_lower (by linarith) hz.le).2 _)
      (Real.exp_pos _).le)
  rcases hs with hl | hr
  · rw [← B.mirror_norm h s, ← weight_mirror s]
    exact he (mirror s) (by rw [mirror_re]; linarith)
  · exact he s hr

end RightData

end Secondgen.Admission.OddURH.WX05

end
