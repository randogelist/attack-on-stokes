import AHVRPNTChecks.GP4D.Spine.Euler

/-! Termwise transport, then Taylor summation on a specified disk.
The coefficient (k+1)! is already in laplaceJet. Taylor summation uses k!. -/

noncomputable section
open Filter Set
open scoped Topology

namespace AHVR.PrimeReconstruction.GP4D

variable {q : ℕ}

def gpTerm (χ : DirichletCharacter ℂ q) (a t : ℝ) (k : ℕ) : ℂ :=
  (chart a t - taylorCenter t) ^ k / (k.factorial : ℂ) *
    (iteratedDeriv k (eulerCorrection χ) (taylorCenter t) -
      laplaceJet (primePowerMoment χ 0) (taylorCenter t) k)

def gpResponse (χ : DirichletCharacter ℂ q) (a t : ℝ) : ℂ :=
  ∑' k : ℕ, gpTerm χ a t k

private theorem center_right (t : ℝ) : 1 < (taylorCenter t).re := by
  change (1 : ℝ) < 2
  norm_num

theorem gpTerm_eq_momentTerm (χ : DirichletCharacter ℂ q) (a t : ℝ) :
    gpTerm χ a t = primeMomentTerm χ a t := by
  funext k
  rw [gpTerm, primeMomentTerm, laplaceJet_moment χ k (center_right t)]

theorem gpTerm_eq_taylorTerm (χ : DirichletCharacter ℂ q) (a t : ℝ) :
    gpTerm χ a t = taylorPrimeTerm χ a t := by
  funext k
  rw [gpTerm, taylorPrimeTerm, eulerGerm_eq_laplaceJet χ k (center_right t)]

/-- A27 transport for any proposed sum, even before convergence is known. -/
theorem hasSum_gp_iff (χ : DirichletCharacter ℂ q) (a t : ℝ) (w : ℂ) :
    HasSum (gpTerm χ a t) w ↔ HasSum (primeMomentTerm χ a t) w := by
  rw [gpTerm_eq_momentTerm]

theorem gpResponse_eq (χ : DirichletCharacter ℂ q) (a t : ℝ) :
    gpResponse χ a t = primeMomentResponse χ a t := by
  rw [gpResponse, primeMomentResponse, gpTerm_eq_momentTerm]

/-- Every Euler-normalized profile agrees with the actual cutoff germ near the center. -/
private theorem germ_eq_profile (χ : DirichletCharacter ℂ q) {D : ℂ → ℂ}
    (hE : EulerNormalizedPrimeLimit χ D) (t : ℝ) :
    eulerGermValue χ =ᶠ[𝓝 (taylorCenter t)] D := by
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds (center_right t)] with z hz
  exact (hE z hz).limUnder_eq

private theorem chart_mem_disk {a r : ℝ} (t : ℝ) (h : |1/2 + a - 2| < r) :
    chart a t ∈ Metric.ball (taylorCenter t) r := by
  rw [mem_ball_iff_norm]
  have he : chart a t - taylorCenter t = ((1/2 + a - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [chart, taylorCenter]
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact h

theorem hasSum_gp_on_disk (χ : DirichletCharacter ℂ q) {D : ℂ → ℂ}
    (hE : EulerNormalizedPrimeLimit χ D) (t : ℝ) {a r : ℝ}
    (hd : DifferentiableOn ℂ D (Metric.ball (taylorCenter t) r))
    (ha : |1/2 + a - 2| < r) :
    HasSum (gpTerm χ a t) (D (chart a t)) := by
  rw [gpTerm_eq_taylorTerm]
  apply (Complex.hasSum_taylorSeries_on_ball hd (chart_mem_disk t ha)).congr_fun
  intro n
  have he := (germ_eq_profile χ hE t).iteratedDeriv_eq n
  simp only [taylorPrimeTerm, he, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Within the Euler half-plane, the arithmetic series gives a genuine sum.
This open radius-one result uses no continuation to the boundary. -/
theorem hasSum_gp_euler (χ : DirichletCharacter ℂ q) (t : ℝ) {a : ℝ}
    (ha : 1/2 < a) (ha' : a < 5/2) :
    HasSum (gpTerm χ a t)
      (eulerCorrection χ (chart a t) - primePowerMoment χ 0 (chart a t)) := by
  let D := eulerCorrection χ - primePowerMoment χ 0
  have hE : EulerNormalizedPrimeLimit χ D := fun _ hz => cutoff_euler_limit χ hz
  have hd : DifferentiableOn ℂ D (Metric.ball (taylorCenter t) 1) := by
    intro z hz
    have hleft := (Complex.abs_re_le_norm (z - taylorCenter t)).trans_lt (mem_ball_iff_norm.mp hz)
    change |z.re - 2| < 1 at hleft
    have hs : 1 < z.re := by linarith only [(abs_lt.mp hleft).1]
    exact ((analyticAt_eulerCorrection χ hs).sub
      (analyticAt_moment_zero χ hs)).differentiableAt.differentiableWithinAt
  exact hasSum_gp_on_disk χ hE t (a := a) hd (by rw [abs_lt]; constructor <;> linarith)

/-- A continuation given as data supplies a radius-3/2 disk and identifies the sum. -/
theorem hasSum_gp_of_continuation (χ : DirichletCharacter ℂ q) {D : ℂ → ℂ}
    (hd : DifferentiableOn ℂ D responseHalfPlane) (hE : EulerNormalizedPrimeLimit χ D)
    (t : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a < 3) :
    HasSum (gpTerm χ a t) (D (chart a t)) := by
  have hball : Metric.ball (taylorCenter t) (3/2) ⊆ responseHalfPlane := by
    intro z hz
    have hleft := (Complex.abs_re_le_norm (z - taylorCenter t)).trans_lt (mem_ball_iff_norm.mp hz)
    change |z.re - 2| < 3/2 at hleft
    change (1/2 : ℝ) < z.re
    linarith only [(abs_lt.mp hleft).1]
  exact hasSum_gp_on_disk χ hE t (a := a) (hd.mono hball)
    (by rw [abs_lt]; constructor <;> linarith)

end AHVR.PrimeReconstruction.GP4D
