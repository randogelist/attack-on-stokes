import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Hardy
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FunProp

/-! A direct criterion using finite prefix inequalities only.
All analytic functions below are fixed before the trial polynomial is chosen.
Gamma enters through its entire reciprocal. No assertion about a limiting
Gram matrix is used by this module. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open OverflowResidueRH Filter Set

def cayley (z : ℂ) : ℂ := (1-z)⁻¹

/-- This expression is regular at z=0. -/
def diskProfile (z : ℂ) : ℂ :=
  entireRiemannXi (cayley z) * (2 * (1-z)^2) * (Complex.Gammaℝ (cayley z))⁻¹

theorem cayley_back {s : ℂ} (hs : 1/2 < s.re) :
    cayley ((s-1)/s) = s := by
  have hn : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    norm_num at hs
  have he : 1 - (s-1)/s = s⁻¹ := by field_simp [hn] <;> ring
  rw [cayley, he, inv_inv]

theorem diskProfile_eq {s : ℂ} (hs : 1/2 < s.re) :
    diskProfile ((s-1)/s) = profile s := by
  have hn : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    norm_num at hs
  have he : 1 - (s-1)/s = s⁻¹ := by field_simp [hn] <;> ring
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith)
  rw [diskProfile, cayley_back hs, he, profile]
  field_simp [hn, hg] <;> ring

def errorFunction {N : ℕ} (q : Fin N → ℝ) (z : ℂ) : ℂ :=
  1 - polynomial q z * diskProfile z

def errorCoeff {N : ℕ} (q : Fin N → ℝ) (n : ℕ) : ℂ :=
  iteratedDeriv n (errorFunction q) 0 / (n.factorial : ℂ)

theorem error_differentiable {N : ℕ} (q : Fin N → ℝ) :
    DifferentiableOn ℂ (errorFunction q) (Metric.ball (0:ℂ) 1) := by
  intro z hz
  have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hne : 1 - z ≠ 0 := by
    intro he
    have hz1 := (sub_eq_zero.mp he).symm
    rw [hz1, norm_one] at hnorm
    exact (lt_irrefl _ hnorm)
  have hsub : DifferentiableAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
  have hc : DifferentiableAt ℂ cayley z := hsub.inv hne
  have hx := (entireRiemannXi_differentiable (cayley z)).comp z hc
  have hg := (Complex.differentiable_Gammaℝ_inv (cayley z)).comp z hc
  have hw : DifferentiableAt ℂ (fun w : ℂ => 2 * (1-w)^2) z := by fun_prop
  have hf : DifferentiableAt ℂ diskProfile z := (hx.mul hw).mul hg
  have hq : DifferentiableAt ℂ (polynomial q) z := by
    unfold polynomial
    fun_prop
  have hone : DifferentiableAt ℂ (fun _ : ℂ => (1:ℂ)) z := by fun_prop
  exact (hone.sub (hq.mul hf)).differentiableWithinAt

theorem error_hasSum {N : ℕ} (q : Fin N → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => errorCoeff q n * z^n) (errorFunction q z) := by
  have hb : z ∈ Metric.ball (0:ℂ) 1 := by simpa [Metric.mem_ball] using hz
  apply (Complex.hasSum_taylorSeries_on_ball (error_differentiable q) hb).congr_fun
  intro n
  simp only [errorCoeff, sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

def PrefixBound {N : ℕ} (q : Fin N → ℝ) (E : ℝ) : Prop :=
  ∀ M : ℕ, (∑ n ∈ Finset.range M, ‖errorCoeff q n‖^2) ≤ E

/-- The order matters. One polynomial must work at all prefix lengths. -/
def SmallPrefixes : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (q : Fin N → ℝ), PrefixBound q ε

theorem prefix_obstruction {N : ℕ} {q : Fin N → ℝ} {E : ℝ}
    (h : PrefixBound q E) {s : ℂ} (hs : 1/2 < s.re) (hz : entireRiemannXi s = 0) :
    2 * s.re - 1 ≤ E * (s.re^2 + s.im^2) := by
  let z := (s-1)/s
  have hnorm : ‖z‖ < 1 := disk_norm_lt_one hs
  have he : errorFunction q z = 1 := by
    simp only [errorFunction, z, diskProfile_eq hs, profile, hz, zero_div, mul_zero, sub_zero]
  have hv := error_hasSum q hnorm
  rw [he] at hv
  have hle : ‖(1:ℂ)‖^2 * (1 - ‖z‖^2) ≤ E :=
    le_of_tendsto_of_tendsto' ((hv.tendsto_sum_nat.norm.pow 2).mul_const (1 - ‖z‖^2))
      tendsto_const_nhds (fun n => (finite_point_energy (errorCoeff q) hnorm.le n).trans (h n))
  rw [norm_one, one_pow, one_mul] at hle
  rw [← disk_gap hs]
  exact mul_le_mul_of_nonneg_right hle (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem right_of_smallPrefixes (h : SmallPrefixes) {s : ℂ} (hs : 1/2 < s.re) :
    entireRiemannXi s ≠ 0 := by
  intro hz
  have hp : 0 < s.re^2 + s.im^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg _)
  let ε := (2*s.re - 1) / (s.re^2 + s.im^2)
  have he : 0 < ε := div_pos (by linarith) hp
  obtain ⟨N, q, hq⟩ := h (ε/2) (half_pos he)
  have hlow : ε ≤ ε/2 := (div_le_iff₀ hp).mpr (prefix_obstruction hq hs hz)
  linarith only [he, hlow]

theorem rh_of_smallPrefixes (h : SmallPrefixes) : _root_.RiemannHypothesis :=
  rh_of_right fun _ hs => right_of_smallPrefixes h hs

end PrimeRadialHeatIsometry.PrincipalBridge

end
