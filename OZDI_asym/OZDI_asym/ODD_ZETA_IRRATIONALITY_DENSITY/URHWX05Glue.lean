import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Overlap

/-!
# WX-05. The entire completion from one continued Euler function

The two open half-planes cover the complex plane. Agreement on the
strip removes any need for boundary limits in the gluing argument.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology ComplexConjugate

namespace RightData

variable {H : StripLFamily} {m : H.Object} (B : RightData H m) {ω : ℂ}

def glue (ω : ℂ) (s : ℂ) : ℂ :=
  if 0 < s.re then B.right s else ω * reflectedValue B.right s

theorem glue_right {s : ℂ} (hs : 0 < s.re) : B.glue ω s = B.right s := if_pos hs

theorem glue_left (h : B.Samples ω) {s : ℂ} (hs : s.re < 1) :
    B.glue ω s = ω * reflectedValue B.right s := by
  by_cases hp : 0 < s.re
  · rw [B.glue_right hp]
    exact B.overlap h ⟨hp, hs⟩
  · exact if_neg hp

theorem glue_diff (h : B.Samples ω) : Differentiable ℂ (B.glue ω) := by
  intro s
  by_cases hs : 0 < s.re
  · refine (B.right_analytic s hs).differentiableAt.congr_of_eventuallyEq ?_
    have ho : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds hs] with t ht
    exact B.glue_right ht
  · have hl : s.re < 1 := by linarith
    have hm : 0 < (mirror s).re := by rw [mirror_re]; linarith
    have hd := mirror_diff_at (B.right_analytic (mirror s) hm).differentiableAt
    refine (hd.const_mul ω).congr_of_eventuallyEq ?_
    have ho : IsOpen {t : ℂ | t.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [ho.mem_nhds hl] with t ht
    exact B.glue_left h ht

theorem glue_inside (h : B.Samples ω) (s : ℂ) (hz : B.glue ω s = 0) :
    InCriticalStrip s := by
  constructor
  · by_contra! hs
    have hm : 1 ≤ (mirror s).re := by rw [mirror_re]; linarith
    rw [B.glue_left h (show s.re < 1 by linarith), reflectedValue] at hz
    exact mul_ne_zero (B.omega_ne h) (by simpa using B.right_ne hm) hz
  · by_contra! hs
    rw [B.glue_right (show 0 < s.re by linarith)] at hz
    exact B.right_ne hs hz

def glueMatch (h : B.Samples ω) : StripMatch H m (B.glue ω) where
  analytic := fun s _ => (B.glue_diff h).analyticAt s
  factor := B.stripMatch.factor
  regular := B.stripMatch.regular
  nonzero := B.stripMatch.nonzero
  samples := by
    obtain ⟨p, hp, _⟩ := H.nonzero m
    refine ⟨p, hp, Eventually.frequently ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (strip_open.mem_nhds hp)] with s hs
    rw [B.glue_right hs.1]
    exact B.stripMatch.eq hs

def completion (h : B.Samples ω) : Completion H m where
  J := B.glue ω
  entire := fun s _ => (B.glue_diff h).analyticAt s
  identify := B.glueMatch h
  inside := B.glue_inside h
  ω := ω
  nonzero := B.omega_ne h
  equation := by
    intro s hs
    rw [B.glue_right hs.1, B.glue_right (mirror_mem hs).1]
    exact B.overlap h hs

theorem mirror_norm (h : B.Samples ω) (s : ℂ) : ‖B.glue ω (mirror s)‖ = ‖B.glue ω s‖ := by
  have he := congrFun (B.completion h).equation_global s
  change B.glue ω s = ω * conj (B.glue ω (mirror s)) at he
  simpa only [norm_mul, B.omega_norm h, one_mul, Complex.norm_conj] using
    (congrArg norm he).symm

end RightData

end Secondgen.Admission.OddURH.WX05

end
