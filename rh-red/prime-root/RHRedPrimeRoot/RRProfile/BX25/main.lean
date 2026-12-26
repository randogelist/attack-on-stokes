import RHRedPrimeRoot.RRProfile.BX25.Spine.Peaks

set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX25

open Filter
open scoped Topology

/-- The measured side values determine the center. The real sample at t
and the kernel at the recovered center then determine the integer order. -/
theorem recover_multiplicity {m : ℤ} {K γ L b : ℝ}
    {T t u v ε signal kernel : ℕ → ℝ}
    (ha : (m : ℝ) * K ≠ 0) (hk : K ≠ 0) (hb : 0 < b)
    (hs : ∀ᶠ n in atTop, 0 < T n ∧
      Readings ((m : ℝ) * K) (T n) γ (t n) (u n) (v n) b (ε n))
    (hε : Tendsto ε atTop (𝓝 0))
    (hl : ∀ᶠ n in atTop, |Real.sqrt (T n) * (γ - t n)| ≤ L)
    (hz : Tendsto (fun n => signal n -
      (m : ℝ) * K * Real.exp (-2 * (Real.sqrt (T n) * (γ - t n)) ^ 2)) atTop (𝓝 0))
    (hker : Tendsto kernel atTop (𝓝 K)) :
    ∀ᶠ n in atTop,
      nearest (Real.exp (2 * (Real.sqrt (T n) *
        (estimate (T n) (t n) (u n) (v n) - t n)) ^ 2) * signal n / kernel n) = m := by
  let a := fun n => Real.sqrt (T n) * (γ - t n)
  let c := fun n => Real.sqrt (T n) * (estimate (T n) (t n) (u n) (v n) - t n)
  have hc : Tendsto (fun _ : ℕ => 4 * b) atTop (𝓝 (4 * b)) := tendsto_const_nhds
  have hr : Tendsto (fun n => ε n / (4 * b)) atTop (𝓝 0) := by
    simpa only [zero_div] using hε.div hc (show 4 * b ≠ 0 by positivity)
  have hd : Tendsto (fun n => c n - a n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro δ hδ
    filter_upwards [hs, Metric.tendsto_nhds.mp hr δ hδ] with n hn he
    rw [Real.dist_eq, sub_zero] at he
    rw [Real.dist_eq, sub_zero]
    have hid : c n - a n =
        Real.sqrt (T n) * (estimate (T n) (t n) (u n) (v n) - γ) := by
      unfold c a
      ring
    rw [hid]
    exact (scaled_center_error ha hn.1 hb hn.2).trans_lt ((le_abs_self _).trans_lt he)
  exact nearest_eventually (peak_limit (a := a) (b := c) hk hl hd hz hker)

#print axioms gaussian_center
#print axioms scaled_center_error
#print axioms peak_limit
#print axioms recover_multiplicity

end RHRedPrimeRoot.RRProfile.BX25
