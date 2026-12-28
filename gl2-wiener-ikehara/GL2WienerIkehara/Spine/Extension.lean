import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Boundary

/-! BX04a. Extend the regular part from the right. Values assigned to H
on the line itself play no role. -/
set_option autoImplicit false
noncomputable section
namespace GL2WienerIkehara
open GL2Improvement.Boundary Filter
open scoped Topology

private def rightExtension (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun u : ℝ => F (z + (u : ℂ)))

private theorem rightExtension_eq {F g : ℂ → ℂ} {z : ℂ} (hz : 1 ≤ z.re)
    (hg : ContinuousAt g z) (he : ∀ᶠ w in 𝓝 z, 1 < w.re → F w = g w) :
    rightExtension F z = g z := by
  have hs : Tendsto (fun u : ℝ => z + (u : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have h : ContinuousAt (fun u : ℝ => z + (u : ℂ)) 0 := by fun_prop
    simpa using h.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have hl : Tendsto (fun u : ℝ => F (z + (u : ℂ))) (𝓝[>] 0) (𝓝 (g z)) := by
    apply (hg.tendsto.comp hs).congr'
    filter_upwards [hs.eventually he, self_mem_nhdsWithin] with u hu hpos
    have hu' : 0 < u := hpos
    have hright : 1 < (z + (u : ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      exact hz.trans_lt (lt_add_of_pos_right z.re hu')
    exact (hu hright).symm
  exact hl.limUnder_eq

/-- Every continuous representative on a neighborhood determines the
same extension throughout its intersection with the closed half-plane. -/
private theorem continuous_patch {F g : ℂ → ℂ} {z : ℂ} (hz : 1 ≤ z.re)
    (hg : ∀ᶠ w in 𝓝 z, ContinuousAt g w)
    (he : ∀ᶠ w in 𝓝 z, 1 < w.re → F w = g w) :
    ContinuousWithinAt (rightExtension F) {w : ℂ | 1 ≤ w.re} z := by
  have hg' : ContinuousWithinAt g {w : ℂ | 1 ≤ w.re} z :=
    hg.self_of_nhds.continuousWithinAt
  refine hg'.congr_of_eventuallyEq_of_mem ?_ hz
  change ∀ᶠ w in 𝓝[{w : ℂ | 1 ≤ w.re}] z, rightExtension F w = g w
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hg, he.eventually_nhds] with w hgw hew hw
  exact rightExtension_eq hw hgw hew

private theorem pole_continuous (m : ℝ) {z : ℂ} (hz : z ≠ 1) :
    ContinuousAt (fun w : ℂ => (m : ℂ) / (w - 1)) z := by
  exact continuousAt_const.div₀ (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hz)

/-- Right-hand analytic germs supply the continuous remainder required
by the Tauberian theorem, with exact agreement on Re s > 1. -/
theorem extend_remainder {H : ℂ → ℂ} {m : ℝ}
    (hc : ContinuousOn H {s : ℂ | 1 < s.re}) (h0 : PoleAt H 0 m)
    (ht : ∀ t : ℝ, t ≠ 0 → PoleAt H t 0) :
    ∃ G : ℂ → ℂ, ContinuousOn G {s : ℂ | 1 ≤ s.re} ∧
      Set.EqOn G (fun s => H s - (m : ℂ) / (s - 1)) {s : ℂ | 1 < s.re} := by
  let F : ℂ → ℂ := fun s => H s - (m : ℂ) / (s - 1)
  have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hi (z : ℂ) (hz : 1 < z.re) : ContinuousAt F z := by
    have hn : z ≠ 1 := by
      rintro rfl
      simpa using hz
    exact (hc.continuousAt (ho.mem_nhds hz)).sub (pole_continuous m hn)
  have hline (t : ℝ) :
      ContinuousWithinAt (rightExtension F) {s : ℂ | 1 ≤ s.re} (edge t) := by
    have hz : 1 ≤ (edge t).re := by simp [edge]
    by_cases h : t = 0
    · subst t
      obtain ⟨g, hg, he⟩ := h0
      refine continuous_patch hz hg.eventually_continuousAt ?_
      filter_upwards [he] with w hw hw'
      have heq : H w = (m : ℂ) / (w - 1) + g w := by
        simpa [edge] using hw hw'
      change H w - (m : ℂ) / (w - 1) = g w
      rw [heq, add_sub_cancel_left]
    · obtain ⟨g, hg, he⟩ := ht t h
      have hn : edge t ≠ 1 := by
        intro heq
        exact h (by simpa [edge] using congrArg Complex.im heq)
      have hnear : ∀ᶠ w in 𝓝 (edge t), w ≠ 1 :=
        (show IsOpen {w : ℂ | w ≠ 1} from isOpen_ne_fun continuous_id continuous_const).mem_nhds hn
      refine continuous_patch (g := fun w => g w - (m : ℂ) / (w - 1)) hz ?_ ?_
      · filter_upwards [hg.eventually_continuousAt, hnear] with w hgw hnw
        exact hgw.sub (pole_continuous m hnw)
      · filter_upwards [he] with w hw hw'
        have heq : H w = g w := by simpa using hw hw'
        simp only [F, heq]
  refine ⟨rightExtension F, ?_, ?_⟩
  · intro z hz
    change 1 ≤ z.re at hz
    rcases hz.eq_or_lt with he | hlt
    · have hrep : z = edge z.im := by
        apply Complex.ext <;> simp [edge, ← he]
      rw [hrep]
      exact hline _
    · have hnear : ∀ᶠ w in 𝓝 z, 1 < w.re := ho.mem_nhds hlt
      exact continuous_patch (g := F) hz (hnear.mono fun w hw => hi w hw)
        (Eventually.of_forall fun _ _ => rfl)
  · intro z hz
    change 1 < z.re at hz
    exact rightExtension_eq hz.le (hi z hz) (Eventually.of_forall fun _ _ => rfl)

end GL2WienerIkehara
end
