import Spine.M04.DualGP
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Scalar comparison and finite-length completion. These are abstract
Hilbert/metric tools; they do not assert native NSE a priori bounds. -/
namespace AttackOnStokes
open Filter Set
open scoped Topology
noncomputable section

/-- Integrating-factor comparison on the closed half-line. -/
theorem scalarDecay_of_deriv_le (E : ℝ → ℝ) (k : ℝ)
    (hE : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ E t)
    (hder : ∀ t : ℝ, 0 ≤ t → deriv E t ≤ -k * E t) :
    ∀ t : ℝ, 0 ≤ t → E t ≤ E 0 * Real.exp (-k * t) := by
  let H : ℝ → ℝ := fun t => Real.exp (k * t) * E t
  have hdH (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt H (Real.exp (k * t) * (k * E t + deriv E t)) t := by
    have hexp : HasDerivAt (fun q : ℝ => Real.exp (k * q))
        (Real.exp (k * t) * k) t := by
      simpa using ((hasDerivAt_id t).const_mul k).exp
    convert hexp.mul (hE t ht).hasDerivAt using 1 <;> first | rfl | ring
  have hanti : AntitoneOn H (Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    · intro t ht
      exact (hdH t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hdH t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdH t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [hder t (interior_subset ht)])
  intro t ht
  have hp : Real.exp (k * t) * E t ≤ E 0 := by
    simpa [H] using hanti (show (0 : ℝ) ∈ Ici 0 by simp)
      (Set.mem_Ici.mpr ht) ht
  have h := mul_le_mul_of_nonneg_left hp (Real.exp_pos (-k * t)).le
  have hcancel : Real.exp (-k * t) * Real.exp (k * t) = 1 := by
    rw [← Real.exp_add, show -k * t + k * t = 0 by ring, Real.exp_zero]
  calc
    E t = Real.exp (-k * t) * (Real.exp (k * t) * E t) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (-k * t) * E 0 := h
    _ = E 0 * Real.exp (-k * t) := mul_comm _ _

variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y]

/-- Exponentially integrable derivative implies an explicit Cauchy tail.
    The estimate is proved by the real-variable norm fencing theorem. -/
omit [CompleteSpace X] in
theorem exponentialSpeed_tail (U : ℝ → X) (K α : ℝ)
    (hK : 0 ≤ K) (hα : 0 < α)
    (hU : ∀ t : ℝ, 0 ≤ t → HasDerivAt U (deriv U t) t)
    (hs : ∀ t : ℝ, 0 ≤ t → ‖deriv U t‖ ≤ K / 2 * Real.exp (-α * t))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    dist (U a) (U b) ≤ K / (2 * α) * Real.exp (-α * a) := by
  let B : ℝ → ℝ := fun t =>
    K / (2 * α) * (Real.exp (-α * a) - Real.exp (-α * t))
  have hB (t : ℝ) : HasDerivAt B (K / 2 * Real.exp (-α * t)) t := by
    have he : HasDerivAt (fun q : ℝ => Real.exp (-α * q))
        (Real.exp (-α * t) * (-α)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-α)).exp
    convert (he.const_sub (Real.exp (-α * a))).const_mul (K / (2 * α))
      using 1 <;> try rfl
    field_simp [ne_of_gt hα]
  have hdiff : ∀ t ∈ Icc a b,
      ContinuousWithinAt (fun q => U q - U a) (Icc a b) t := by
    intro t ht
    exact ((hU t (ha.trans ht.1)).sub_const (U a)).continuousAt.continuousWithinAt
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun q => U q - U a) (a := a) (b := b) (f' := deriv U)
    (B := B) (B' := fun t => K / 2 * Real.exp (-α * t))
    hdiff
    (fun t ht => ((hU t (ha.trans ht.1)).sub_const (U a)).hasDerivWithinAt)
    (by simp [B]) hB (fun t ht => hs t (ha.trans ht.1))
  have hb := hfence (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  rw [dist_comm, dist_eq_norm]
  exact hb.trans (by
    dsimp [B]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.exp_pos (-α * b)])

/-- Finite-length target hit, using integer certificate times.
    No compactness or pre-existing zero of graph is a premise. -/
theorem targetHit_of_exponentialBounds (graph : X → Y) (y : Y)
    (U : ℝ → X) (K α : ℝ) (hK : 0 ≤ K) (hα : 0 < α)
    (hg : Continuous graph)
    (hU : ∀ t : ℝ, 0 ≤ t → HasDerivAt U (deriv U t) t)
    (hr : ∀ t : ℝ, 0 ≤ t → ‖graph (U t) - y‖ ≤ K * Real.exp (-α * t))
    (hs : ∀ t : ℝ, 0 ≤ t → ‖deriv U t‖ ≤ K / 2 * Real.exp (-α * t)) :
    ∃ x : X, graph x = y := by
  have he : Tendsto (fun n : ℕ => Real.exp (-α * (n : ℝ))) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hα)).2
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have htail : Tendsto (fun n : ℕ => K / (2 * α) * Real.exp (-α * (n : ℝ)))
      atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => K / (2 * α)) atTop
        (𝓝 (K / (2 * α))) := tendsto_const_nhds
    simpa only [mul_zero] using hc.mul he
  have hC : CauchySeq (fun n : ℕ => U (n : ℝ)) := by
    apply cauchySeq_of_le_tendsto_0' (fun n : ℕ => K / (2 * α) * Real.exp (-α * (n : ℝ)))
    · intro n m hnm
      exact exponentialSpeed_tail U K α hK hα hU hs n m (by positivity)
        (by exact_mod_cast hnm)
    · exact htail
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  have hc : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
  have hupper : Tendsto (fun n : ℕ => K * Real.exp (-α * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hc.mul he
  have hlim : Tendsto (fun n : ℕ => ‖graph (U (n : ℝ)) - y‖)
      atTop (𝓝 ‖graph x - y‖) :=
    (((hg.continuousAt : ContinuousAt graph x).tendsto.comp hx).sub
      tendsto_const_nhds).norm
  have hle : ‖graph x - y‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' hlim hupper
      (fun n : ℕ => hr (n : ℝ) (Nat.cast_nonneg n))
  have hz : ‖graph x - y‖ = 0 := le_antisymm hle (norm_nonneg _)
  exact ⟨x, sub_eq_zero.mp (norm_eq_zero.mp hz)⟩

end
end AttackOnStokes
