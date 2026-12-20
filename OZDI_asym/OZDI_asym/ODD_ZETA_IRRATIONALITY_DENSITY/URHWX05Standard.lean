import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Pairing
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05BandFactors
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05OuterCircle

/-!
# WX-05. From the uncorrected functional equation to circle growth

The supplier gives the pole-cleared Euler continuation, boundary
orders and archimedean parameters. The samples and high-ordinate
estimate refer to Λ before the paired corrections are introduced.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology ComplexConjugate

structure StandardData (H : StripLFamily) (m : H.Object) where
  arithmetic : EulerMatch H m
  poles : OnBoundary arithmetic.data.pole
  Z : Polynomial ℂ
  zeros : OnBoundary Z
  orders : ∀ s : ℂ, s.re = 1 →
    analyticOrderAt arithmetic.U s = analyticOrderAt (fun z => Z.eval z) s
  Q : ℝ
  positive : 0 < Q
  degree : ℕ
  μ : Fin degree → ℂ
  shifts : ∀ i, 0 ≤ (μ i).re

namespace StandardData

variable {H : StripLFamily} {m : H.Object} (S : StandardData H m) {ω : ℂ}

def P : Polynomial ℂ := S.arithmetic.data.pole

def arch : GammaData :=
  ⟨S.Q, S.positive, S.degree, S.μ, S.shifts, mate S.P, fun _ hs => S.poles.mate_ne hs⟩

def data : RightData H m :=
  S.arithmetic.withGamma S.arch (paired S.Z)
    (fun _ hs => S.poles.ne hs.ne') S.zeros.paired_roots
    (fun s hs => (S.orders s hs).trans (S.zeros.paired_order (s := s) (by linarith)).symm)

/-- Only strip points and sufficiently high ordinates are used. -/
def Λ (s : ℂ) : ℂ :=
  ((S.Q : ℂ) ^ (s / 2) * ∏ i, Complex.Gammaℝ (s + S.μ i)) *
    (S.arithmetic.U s / S.P.eval s)

def correction (s : ℂ) : ℂ := (paired S.P).eval s / (paired S.Z).eval s

theorem symmetry (s : ℂ) : conj (S.correction (mirror s)) = S.correction s := by
  rw [correction, map_div₀, paired_mirror, paired_mirror, correction]

theorem raw_eq {s : ℂ} (hp : S.P.eval s ≠ 0) :
    S.data.raw s = S.correction s * S.Λ s := by
  calc
    S.data.raw s = S.data.raw s * (S.P.eval s * (S.P.eval s)⁻¹) := by
      rw [mul_inv_cancel₀ hp, mul_one]
    _ = _ := by
      change ((mate S.P).eval s *
        ((S.Q : ℂ) ^ (s / 2) * ∏ i, Complex.Gammaℝ (s + S.μ i)) *
        (S.arithmetic.U s / (paired S.Z).eval s)) * _ = _
      rw [correction, Λ, show (paired S.P).eval s =
        S.P.eval s * (mate S.P).eval s from Polynomial.eval_mul]
      simp only [div_eq_mul_inv]
      ring

theorem corrected_samples (h : SampleEquation S.Λ ω) : S.data.Samples ω := by
  obtain ⟨p, hp, he⟩ := h
  have ht : ∀ᶠ z in 𝓝[≠] p, z ∈ strip :=
    mem_nhdsWithin_of_mem_nhds (strip_open.mem_nhds hp)
  refine ⟨p, hp, (he.and_eventually ht).mono fun s hs => ?_⟩
  have hn : S.P.eval s ≠ 0 := S.poles.ne hs.2.2.ne
  have hm : S.P.eval (mirror s) ≠ 0 := S.poles.ne (mirror_mem hs.2).2.ne
  rw [S.raw_eq hn, S.raw_eq hm, map_mul, S.symmetry, hs.1]
  ring

theorem corrected_band (hb : BandGrowth S.Λ) : S.data.HalfBand := by
  have hc : BandGrowth S.correction := BandGrowth.rational _ _
  refine (hc.mul hb).eventually_eq ?_
  filter_upwards [S.poles.high] with T ht s hs
  exact (S.raw_eq (ht s hs)).symm

theorem outer : ∃ k : ℕ, S.data.Outer k :=
  S.data.outer_of_factor S.arch.controlled

theorem circle (h : SampleEquation S.Λ ω) (hb : BandGrowth S.Λ) :
    (S.data.completion (S.corrected_samples h)).CircleGrowth := by
  obtain ⟨k, hk⟩ := S.outer
  exact S.data.growth (S.corrected_samples h) hk (S.corrected_band hb)

end StandardData

end Secondgen.Admission.OddURH.WX05

end
