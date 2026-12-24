import Spine.BondSiegelAnalyticAssembly
import Mathlib.Topology.Instances.Rat.Lemmas

namespace IsingMatching

/-- Rational anchor admission by density, inside a real neighborhood
where the complex polynomial image is sufficiently small. -/
theorem BOND_RATIONAL_ANCHOR
    (F : ℂ → ℂ) (v : ℝ) (rho delta : ℝ)
    (hrho : 0 < rho) (hd : 0 < delta)
    (hzero : F (v : ℂ) = 0)
    (hc : ContinuousAt (fun x : ℝ => F (x : ℂ)) v) :
    ∃ u : ℚ, v-delta < (u : ℝ) ∧ (u : ℝ) < v ∧
      3 * ‖F (u : ℂ)‖ < rho := by
  have he : ∀ᶠ x in nhds v, ‖F (x : ℂ)‖ < rho / 3 := by
    have ht := hc.norm
    apply ht.eventually_lt
    simpa [hzero] using (show 0 < rho / 3 by positivity)
  obtain ⟨eps, heps, hball⟩ := Metric.eventually_nhds_iff.mp he
  let d := min delta eps
  have hdpos : 0 < d := lt_min hd heps
  obtain ⟨u, hu, huv⟩ := exists_rat_btwn (show v-d < v by linarith)
  refine ⟨u, ?_, huv, ?_⟩
  · have hh : d ≤ delta := min_le_left _ _
    linarith
  · have hde : d ≤ eps := min_le_right _ _
    have hb : dist (u : ℝ) v < eps := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr huv)]
      linarith
    have hh := hball (u : ℝ) hb
    push_cast at hh
    linarith

end IsingMatching
