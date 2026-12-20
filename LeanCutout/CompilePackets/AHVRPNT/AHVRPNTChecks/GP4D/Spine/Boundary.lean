import AHVRPNTChecks.GP4D.Spine.Taylor

/-! A21 supplies the continuation and the boundary limit.
The consequence A28 uses the same witness, with the original moving width. -/

noncomputable section
open Filter
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction.GP4D

variable {q : ℕ} [NeZero q]

/-- At every sufficiently large X the whole functions of t agree. -/
theorem gpResponse_eventually (χ : DirichletCharacter ℂ q) {D : ℂ → ℂ}
    (hd : DifferentiableOn ℂ D responseHalfPlane) (hE : EulerNormalizedPrimeLimit χ D) :
    ∀ᶠ X : ℕ in atTop, gpResponse χ (width X) = fun t => D (responsePoint X t) := by
  filter_upwards [width_eventually_pos,
    width_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 3 by norm_num))] with X h0 h3
  funext t
  exact (hasSum_gp_of_continuation χ hd hE t h0 h3).tsum_eq

/-- Here the limit is transported after summing at each interior point.
No interchange of a boundary limit with an infinite sum or integral is used. -/
theorem gp_boundary_of_continued (χ : DirichletCharacter ℂ q)
    (h : ContinuedPrimeReconstruction χ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (fun t => (gpResponse χ (width X) t).re) f)
      atTop (𝓝 (zeroStatistic χ f)) := by
  obtain ⟨D, hd, he, _, hlim⟩ := h
  apply (hlim f).congr'
  filter_upwards [gpResponse_eventually χ hd he] with X hX
  simp only [hX]

theorem moment_boundary_of_continued (χ : DirichletCharacter ℂ q)
    (h : ContinuedPrimeReconstruction χ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic
      (fun t => (primeMomentResponse χ (width X) t).re) f)
      atTop (𝓝 (zeroStatistic χ f)) := by
  simpa only [gpResponse_eq] using gp_boundary_of_continued χ h f

end AHVR.PrimeReconstruction.GP4D
