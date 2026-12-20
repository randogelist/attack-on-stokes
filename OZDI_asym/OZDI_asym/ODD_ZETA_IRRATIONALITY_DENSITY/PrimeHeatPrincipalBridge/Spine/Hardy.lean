import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CX_PNT_Q_FOURTH.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Point

/-! The Hardy approximation criterion, expressed in coefficient space.
The only smallness assumption in the direct criterion is SmallHardy. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open OverflowResidueRH

/-- This quotient is (s-1) ζ(s)/s with its principal value at s=1.
The entire numerator makes evaluation at a zero immediate. -/
def profile (s : ℂ) : ℂ :=
  entireRiemannXi s / ((1/2 : ℂ) * s^2 * Complex.Gammaℝ s)

def polynomial {N : ℕ} (q : Fin N → ℝ) (z : ℂ) : ℂ :=
  ∑ i, (q i : ℂ) * z^i.val

/-- A series for the residual, at every point of the open disk.
The coefficient series and the energy series both have actual sums. -/
def Residual {N : ℕ} (q : Fin N → ℝ) (E : ℝ) : Prop :=
  ∃ c : ℕ → ℂ, HasSum (fun n => ‖c n‖^2) E ∧
    ∀ s : ℂ, 1/2 < s.re →
      HasSum (fun n => c n * ((s-1)/s)^n)
        (1 - polynomial q ((s-1)/s) * profile s)

def SmallHardy : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (q : Fin N → ℝ) (E : ℝ), Residual q E ∧ E < ε

/-- A series for QF yields a residual by changing only the constant
coordinate and negating the others. -/
theorem residual_of_product {N : ℕ} (hn : 0 < N) (q : Fin N → ℝ)
    {c : ℕ → ℂ} {B : ℝ} (hc : c 0 = (q ⟨0, hn⟩ : ℂ))
    (he : HasSum (fun n => ‖c n‖^2) B)
    (hv : ∀ s : ℂ, 1/2 < s.re → HasSum (fun n => c n * ((s-1)/s)^n)
      (polynomial q ((s-1)/s) * profile s)) :
    Residual q (1 - 2 * q ⟨0,hn⟩ + B) := by
  let d : ℕ → ℂ := fun n => (if n = 0 then 1 else 0) - c n
  refine ⟨d, ?_, ?_⟩
  · have htail := (hasSum_nat_add_iff' 1).mpr he
    rw [← hasSum_nat_add_iff' 1]
    have hdiff : ‖d 0‖^2 = 1 - 2 * q ⟨0,hn⟩ + ‖c 0‖^2 := by
      simp only [d, if_true, hc, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp only [Finset.sum_range_one, hdiff]
    rw [show 1 - 2 * q ⟨0,hn⟩ + B - (1 - 2 * q ⟨0,hn⟩ + ‖c 0‖^2) =
      B - ‖c 0‖^2 by ring]
    simpa [d] using htail
  · intro s hs
    have htail := (hasSum_nat_add_iff' 1).mpr (hv s hs)
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, mul_one]
    rw [show 1 - polynomial q ((s-1)/s) * profile s - d 0 =
      -(polynomial q ((s-1)/s) * profile s - c 0) by simp only [d, if_true]; ring]
    simpa [d] using htail.neg

theorem residual_obstruction {N : ℕ} {q : Fin N → ℝ} {E : ℝ}
    (h : Residual q E) {s : ℂ} (hs : 1/2 < s.re) (hz : entireRiemannXi s = 0) :
    2 * s.re - 1 ≤ E * (s.re^2 + s.im^2) := by
  obtain ⟨c, he, hv⟩ := h
  have hw := hv s hs
  simp only [profile, hz, zero_div, mul_zero, sub_zero] at hw
  exact half_plane_energy hs he hw

/-- No strip bound or Euler-domain continuation is needed at this step. -/
theorem right_of_smallHardy (h : SmallHardy) {s : ℂ} (hs : 1/2 < s.re) :
    entireRiemannXi s ≠ 0 := by
  intro hz
  have hp : 0 < s.re^2 + s.im^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg _)
  obtain ⟨N, q, E, hr, hlt⟩ :=
    h ((2*s.re-1) / (s.re^2 + s.im^2)) (div_pos (by linarith) hp)
  exact (not_lt_of_ge (residual_obstruction hr hs hz)) ((lt_div_iff₀ hp).mp hlt)

theorem rh_of_right (h : ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s ≠ 0) :
    _root_.RiemannHypothesis := by
  apply riemannHypothesis_iff_entireRiemannXi_zeros_on_critical_line.mpr
  intro s hz
  apply le_antisymm
  · exact le_of_not_gt fun hs => h s hs hz
  · apply le_of_not_gt
    intro hs
    have hr : 1/2 < (1-s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    apply h (1-s) hr
    rw [entireRiemannXi_one_sub, hz]

theorem rh_of_smallHardy (h : SmallHardy) : _root_.RiemannHypothesis :=
  rh_of_right fun _ hs => right_of_smallHardy h hs

end PrimeRadialHeatIsometry.PrincipalBridge

end
