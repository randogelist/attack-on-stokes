import Ramanujanse.T3Liouville.WindowApprox.main

/-! A slab with bounded enstrophy costs at most a constant times the
energy at the left endpoint. This works at zero and at late restarts. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB
open AttackOnStokes.XRegular
open scoped Topology Interval

namespace T3Liouville.R89

private theorem rate_sign {ν z A : ℝ} (hν : 0 < ν) (hz : 0 ≤ z) (hu : z ≤ A) :
    2 * ν ^ 4 * (z ^ 2 / ν ^ 3) + A * (-2 * ν * z) ≤ 0 := by
  calc
    _ = 2 * ν * (z ^ 2 / ν ^ 3 * ν ^ 3) + A * (-2 * ν * z) := by ring
    _ = 2 * ν * z * (z - A) := by
      rw [div_mul_cancel₀ _ (pow_pos hν 3).ne']
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu)

theorem slab_cost (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    {s t B : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hB : 0 ≤ B)
    (hd : ∀ r ∈ Icc s t, canonicalD ν hν a n r ≤ B) :
    paid ν hν a n t - paid ν hν a n s ≤
      B * coefficientEnergy (n+1) (state ν hν a n s) / (2 * ν ^ 4) := by
  let g := canonicalFamily ν hν a n
  let E : ℝ → ℝ := fun r => coefficientEnergy (n+1) (g.coeff r)
  let F : ℝ → ℝ := fun r => 2 * ν ^ 4 * paid ν hν a n r + B * E r
  have hc : ContinuousOn F (Icc s t) := by
    have hcE : ContinuousOn E (Ici 0) := g.coefficientEnergy_continuousOn
    exact ((continuousOn_const.mul (paid_continuous ν hν a n)).add
      (continuousOn_const.mul hcE)).mono (fun _ hr => hs.trans hr.1)
  have hder : ∀ r ∈ interior (Icc s t), ∃ d : ℝ, HasDerivAt F d r ∧ d ≤ 0 := by
    rw [interior_Icc]
    intro r hr
    have hr0 : 0 < r := hs.trans_lt hr.1
    have he : HasDerivAt E (-2 * ν * canonicalD ν hν a n r) r :=
      (g.coefficientEnergy_identity hr0.le).hasDerivAt (Ici_mem_nhds hr0)
    exact ⟨_, ((paid_deriv ν hν a n r hr0).const_mul (2 * ν ^ 4)).add
      (he.const_mul B), rate_sign hν (canonicalD_nonneg ν hν a n r)
        (hd r ⟨hr.1.le, hr.2.le⟩)⟩
  have hm : AntitoneOn F (Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t) hc ?_ ?_
    · intro r hr
      obtain ⟨_, hr', _⟩ := hder r hr
      exact hr'.differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨_, hr', hle⟩ := hder r hr
      exact hr'.deriv.trans_le hle
  have hf := hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  have hp : 0 ≤ B * E t := mul_nonneg hB (coefficientEnergy_nonneg _ _)
  apply (le_div_iff₀ (by positivity : 0 < 2 * ν ^ 4)).mpr
  change _ ≤ B * E s
  dsimp only [F] at hf
  linarith only [hf, hp]

theorem initial_cost (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    {T B R : ℝ} (hT : 0 ≤ T) (hi : canonicalD ν hν a n 0 ≤ R ^ 2)
    (hd : ∀ r ∈ Icc 0 T, canonicalD ν hν a n r ≤ B) :
    paid ν hν a n T ≤ max B 0 * R ^ 2 / (2 * ν ^ 4) := by
  have h := slab_cost ν hν a n le_rfl hT (le_max_right B 0)
    (fun r hr => (hd r hr).trans (le_max_left _ _))
  rw [paid_zero, sub_zero] at h
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((coefficientEnergy_le_dissipation _ _).trans hi)
      (le_max_right B 0)) (by positivity))

end T3Liouville.R89
end
