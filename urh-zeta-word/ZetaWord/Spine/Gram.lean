import ZetaWord.Spine.Arch
import ZetaWord.Spine.Limit
import AHVRPNTChecks.PrimeHeatPrincipalBridge.Spine.Poisson

/-! The zero-location input is visible at the point where it enters. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace URHConditional.ZetaWord

open OverflowResidueRH

def poisson (t : ℝ) (i : ℕ) : ℝ := width i / (t^2 + (width i)^2)

theorem poisson_positive (t : ℝ) : Positive (pick (poisson t)) := by
  let y (i : ℕ) := t / (t^2 + (width i)^2)
  have he : pick (poisson t) = fun i j =>
      poisson t i * poisson t j + y i * y j := by
    funext i j
    have hi := width_pos i
    have hj := width_pos j
    have hi' : 0 < t^2 + width i ^ 2 := by positivity
    have hj' : 0 < t^2 + width j ^ 2 := by positivity
    rw [pick, width_sum]
    apply (div_eq_iff (add_pos hi hj).ne').mpr
    dsimp only [poisson, y]
    field_simp [hi'.ne', hj'.ne'] <;> ring
  rw [he]
  exact (outer_positive (poisson t)).plus (outer_positive y)

def response (i : ℕ) : ℝ :=
  (logDerivativeResponse entireRiemannXi (node i : ℂ)).re

theorem response_series (hrh : RiemannHypothesis) (i : ℕ) :
    HasSum (fun z => poisson (AHVR.xiOrdinate z) i) (response i) := by
  have hc : AHVR.chart (width i) 0 = (node i : ℂ) := by
    apply Complex.ext
    · change 1 / 2 + width i = node i
      unfold width node
      ring
    · rfl
  have h := AHVR.PrimeReconstruction.HeatLink.all_occurrences hrh 0
    (width i) (width_pos i)
  rw [hc] at h
  simpa only [poisson, response, zero_sub, neg_sq] using h

theorem response_positive (hrh : RiemannHypothesis) : Positive (pick response) := by
  refine positive_series (fun z => pick (poisson (AHVR.xiOrdinate z)))
    (fun z => poisson_positive (AHVR.xiOrdinate z)) ?_
  intro i j
  exact ((response_series hrh i).add (response_series hrh j)).div_const
    (11 + (i : ℝ) + (j : ℝ))

theorem sample_identity :
    exactSample = fun i => response i + archPart 60 i := by
  funext i
  have hp : node i - 1 = 5 + (i : ℝ) := by unfold node; ring
  rw [exactSample, response, euler_node, hp, archPart]
  ring

theorem exact_gram (hrh : RiemannHypothesis) : Positive (pick exactSample) := by
  rw [sample_identity]
  exact pick_add (response_positive hrh) (arch_positive 60 (by norm_num))

end URHConditional.ZetaWord
end
