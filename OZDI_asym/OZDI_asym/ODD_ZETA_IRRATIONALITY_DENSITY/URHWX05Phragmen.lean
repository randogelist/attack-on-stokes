import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Band
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# WX-05. Polynomial growth throughout the vertical band

Use the symmetric weight (s+2)(3−s) to normalize both boundary lines
with one polynomial. Its zeros lie strictly outside the closed band.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH Asymptotics
open scoped Topology

theorem BandBound.maximum {f : ℂ → ℂ} {M : ℝ} (hb : BandBound f)
    (hd : DiffContOnCl ℂ f openBand)
    (he : ∀ s : ℂ, s.re = -1 ∨ s.re = 2 → ‖f s‖ ≤ M)
    {s : ℂ} (ha : -1 ≤ s.re) (hc : s.re ≤ 2) : ‖f s‖ ≤ M := by
  obtain ⟨C, d, h⟩ := hb
  refine PhragmenLindelof.vertical_strip (f := f) hd ?_
    (fun z hz => he z (Or.inl hz)) (fun z hz => he z (Or.inr hz)) ha hc
  refine ⟨Real.pi / 6, by linarith [Real.pi_pos], 1, IsBigO.of_bound' ?_⟩
  apply eventually_inf_principal.mpr
  apply eventually_comap.mpr
  have hl := ((isLittleO_pow_exp_pos_mul_atTop d
    (show 0 < Real.pi / 6 by positivity)).const_mul_left C).eventuallyLE
  filter_upwards [h, hl] with T ht hT z hz hz'
  change |z.im| = T at hz
  change ‖f z‖ ≤ ‖Real.exp (1 * Real.exp (Real.pi / 6 * |z.im|))‖
  rw [hz, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (ht z hz' hz).trans (Real.exp_le_exp.mpr ?_)
  change ‖C * T ^ d‖ ≤ ‖Real.exp (Real.pi / 6 * T)‖ at hT
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hT
  exact (le_abs_self _).trans hT

theorem band_polynomial {f : ℂ → ℂ} {M : ℝ} {n : ℕ} (hf : Differentiable ℂ f)
    (hb : BandBound f) (he : ∀ s : ℂ, s.re = -1 ∨ s.re = 2 →
      ‖f s‖ ≤ M * ‖bandWeight s‖ ^ n)
    {s : ℂ} (ha : -1 ≤ s.re) (hc : s.re ≤ 2) :
    ‖f s‖ ≤ M * ‖bandWeight s‖ ^ n := by
  let g := fun z => f z / bandWeight z ^ n
  have hp (z : ℂ) (hl : -1 ≤ z.re) (hr : z.re ≤ 2) : 0 < ‖bandWeight z‖ :=
    zero_lt_one.trans_le (weight_one hl hr)
  have heq (z : ℂ) : ‖g z‖ = ‖f z‖ / ‖bandWeight z‖ ^ n := by
    simp only [g, norm_div, norm_pow]
  have hd : DiffContOnCl ℂ g openBand := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    obtain ⟨hl, hr⟩ := closure_band hz
    have hw : DifferentiableAt ℂ (fun w => bandWeight w ^ n) z := by
      unfold bandWeight
      fun_prop
    exact ((hf z).div hw (pow_ne_zero n (norm_pos_iff.mp (hp z hl hr)))).differentiableWithinAt
  have hg : BandBound g := by
    obtain ⟨C, d, h⟩ := hb
    refine ⟨C, d, ?_⟩
    filter_upwards [h] with T ht z hz hi
    rw [heq z]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (weight_one hz.1.le hz.2.le))).trans
      (ht z hz hi)
  have hedge (z : ℂ) (hz : z.re = -1 ∨ z.re = 2) : ‖g z‖ ≤ M := by
    have hw := hp z (by rcases hz with h | h <;> linarith) (by rcases hz with h | h <;> linarith)
    rw [heq z, div_le_iff₀ (pow_pos hw _)]
    exact he z hz
  have h := hg.maximum hd hedge ha hc
  rwa [heq s, div_le_iff₀ (pow_pos (hp s ha hc) _)] at h

namespace RightData

variable {H : StripLFamily} {m : H.Object} (B : RightData H m) {ω : ℂ} {k : ℕ}

theorem in_band (h : B.Samples ω) (ho : B.Outer k) (hb : B.HalfBand)
    {s : ℂ} (ha : -1 ≤ s.re) (hc : s.re ≤ 2) :
    ‖B.glue ω s‖ ≤ Real.exp B.total * ‖bandWeight s‖ ^ (2*k) :=
  band_polynomial (B.glue_diff h) (B.band_bound h hb) (fun _ hz => B.edge_weight h ho hz) ha hc

end RightData

end Secondgen.Admission.OddURH.WX05

end
