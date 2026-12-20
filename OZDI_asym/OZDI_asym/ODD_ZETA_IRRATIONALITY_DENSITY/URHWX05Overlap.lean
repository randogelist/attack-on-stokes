import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Boundary
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Symmetry

/-!
# WX-05. The sampled functional equation on the overlap

The sampled identity uses the plain quotient. All denominators there
are nonzero. A nonzero strip value forces the multiplier to have norm one.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology ComplexConjugate

theorem mirror_diff_at {f : ℂ → ℂ} {s : ℂ}
    (h : DifferentiableAt ℂ f (mirror s)) : DifferentiableAt ℂ (reflectedValue f) s := by
  have hd := h.hasDerivAt.conj_conj
  have hm : conj (mirror s) = 1 - s := by simp [mirror]
  rw [hm] at hd
  exact (hd.comp s ((hasDerivAt_id' s).const_sub (1 : ℂ))).differentiableAt

def SampleEquation (J : ℂ → ℂ) (ω : ℂ) : Prop :=
  ∃ p ∈ strip, ∃ᶠ s in 𝓝[≠] p, J s = ω * conj (J (mirror s))

variable {H : StripLFamily} {m : H.Object} {J : ℂ → ℂ} {ω : ℂ}

theorem StripMatch.equation_of_samples (M : StripMatch H m J) (h : SampleEquation J ω)
    {s : ℂ} (hs : s ∈ strip) : J s = ω * conj (J (mirror s)) := by
  let g := fun t => ω * reflectedValue J t
  have hg : DifferentiableOn ℂ g strip := by
    intro t ht
    have hd := (M.analytic (mirror t) (mirror_mem ht)).differentiableAt
    exact ((mirror_diff_at hd).const_mul ω).differentiableWithinAt
  obtain ⟨p, hp, he⟩ := h
  exact M.analytic.eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd strip_open) strip_preconnected hp he hs

/-- Reflection alone needs no continuation to the two boundary lines. -/
theorem StripMatch.reflect_of_samples (M : StripMatch H m J) (h : SampleEquation J ω) :
    ReflectLeft (H.marked.nontrivialZero m) := by
  apply M.reflect
  intro s hs hz
  rw [M.equation_of_samples h (mirror_mem hs), mirror_twice, hz, map_zero, mul_zero]

namespace RightData

variable (B : RightData H m)

def Samples (ω : ℂ) : Prop := SampleEquation B.raw ω

theorem strip_eq {s : ℂ} (hs : s ∈ strip) : B.right s = B.raw s :=
  B.right_eq hs.1 (B.den_ne hs.1 hs.2.ne)

def stripMatch : StripMatch H m B.right where
  analytic := fun s hs => B.right_analytic s hs.1
  factor := B.F * (B.arithmetic.identify.factor / B.den)
  regular := fun s hs => (B.regular s hs.1).mul
    ((B.arithmetic.identify.regular s hs).div (B.den_analytic s) (B.den_ne hs.1 hs.2.ne))
  nonzero := fun s hs => mul_ne_zero (B.unit s hs.1)
    (div_ne_zero (B.arithmetic.identify.nonzero s hs) (B.den_ne hs.1 hs.2.ne))
  samples := by
    obtain ⟨p, hp, _⟩ := H.nonzero m
    refine ⟨p, hp, Eventually.frequently ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (strip_open.mem_nhds hp)] with s hs
    rw [B.strip_eq hs, raw, B.arithmetic.identify.eq hs]
    simp only [Pi.mul_apply, div_eq_mul_inv, Pi.inv_apply]
    ring

theorem overlap (h : B.Samples ω) {s : ℂ} (hs : s ∈ strip) :
    B.right s = ω * conj (B.right (mirror s)) := by
  refine B.stripMatch.equation_of_samples (ω := ω) ?_ hs
  obtain ⟨p, hp, he⟩ := h
  have ht : ∀ᶠ t in 𝓝[≠] p, t ∈ strip :=
    mem_nhdsWithin_of_mem_nhds (strip_open.mem_nhds hp)
  refine ⟨p, hp, (he.and_eventually ht).mono fun t hh => ?_⟩
  rw [B.strip_eq hh.2, B.strip_eq (mirror_mem hh.2)]
  exact hh.1

theorem omega_norm (h : B.Samples ω) : ‖ω‖ = 1 := by
  obtain ⟨p, hp, hn⟩ := H.nonzero m
  have hv : B.right p ≠ 0 := fun h₀ => hn ((B.stripMatch.zero_iff hp).mp h₀)
  have he : ‖B.right p‖ = ‖ω‖ * ‖B.right (mirror p)‖ := by
    simpa only [norm_mul, Complex.norm_conj] using congrArg norm (B.overlap h hp)
  have he' : ‖B.right (mirror p)‖ = ‖ω‖ * ‖B.right p‖ := by
    simpa only [norm_mul, Complex.norm_conj, mirror_twice] using
      congrArg norm (B.overlap h (mirror_mem hp))
  have hs : ‖ω‖ * ‖ω‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv)
    rw [mul_assoc, ← he', ← he, one_mul]
  nlinarith [norm_nonneg ω]

theorem omega_ne (h : B.Samples ω) : ω ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [B.omega_norm h]; exact one_ne_zero)

end RightData

end Secondgen.Admission.OddURH.WX05

end
