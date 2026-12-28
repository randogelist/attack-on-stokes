import GL2WienerIkehara.Spine.Cutoff
import GL2WienerIkehara.Spine.LocalBand
import GL2WienerIkehara.Spine.LocalKernel
import GL2WienerIkehara.Spine.LocalLimit
import GL2WienerIkehara.Spine.ShortInterval

/-! BX04d. A single pole germ gives a global linear bound.
No hypothesis concerns the other points on the boundary. -/

set_option autoImplicit false
noncomputable section

namespace GL2WienerIkehara
open GL2Improvement.Boundary
open scoped ContDiff

variable {c : ℕ → ℝ} {H : ℂ → ℂ} {m : ℝ}

/-- The exact Chebyshev predicate of the project Wiener module. -/
theorem cheby_of_origin (hc : ∀ n, 0 ≤ c n) (hexp : Expansion c H)
    (h0 : PoleAt H 0 m) : cheby (coeff c) := by
  obtain ⟨r, K, hr, hband⟩ := origin_band h0
  obtain ⟨ψ, hs, hcomp, hpos, hp0, hsupp⟩ := small_kernel r hr
  let W : CS 2 ℂ := ⟨ψ, hs.of_le (by norm_cast), hcomp⟩
  obtain ⟨B, hB⟩ := filtered_band_bound hexp W hsupp hband
  refine auto_cheby_bootstrap_induction (f := shifted c) (shifted_nonneg hc) ?_
  refine short_interval_of_weight (shifted_nonneg hc) B ψ hs hcomp hpos hp0 ?_
  intro x hx
  exact filtered_bound_at_one (x := x) (B := B) W (shifted_nonneg hc)
    (summable_nterm hexp) hpos (hB x hx)

/-- Return to the unshifted, inclusive cutoff, uniformly for all real X ≥ 1. -/
theorem linear_bound_of_origin (hc : ∀ n, 0 ≤ c n) (hexp : Expansion c H)
    (h0 : PoleAt H 0 m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X →
      (∑ n ∈ Finset.range ⌊X⌋₊, c n) ≤ B * X := by
  obtain ⟨C, hC⟩ := cheby_of_origin hc hexp h0
  have hn : (fun n => ‖coeff c n‖) = shifted c := by
    funext n
    exact (Complex.norm_real (shifted c n)).trans
      (Real.norm_of_nonneg (show 0 ≤ shifted c n from shifted_nonneg hc n))
  have hC0 : 0 ≤ C := by
    have h := hC 1
    rw [hn] at h
    simpa [cumsum, shifted] using h
  refine ⟨2 * C, by positivity, ?_⟩
  intro X hx
  have h := hC (⌊X⌋₊ + 1)
  rw [hn, shifted_cumsum, Nat.cast_add, Nat.cast_one] at h
  calc
    _ ≤ C * ((⌊X⌋₊ : ℝ) + 1) := h
    _ ≤ C * (X + X) := mul_le_mul_of_nonneg_left
      (add_le_add (Nat.floor_le (zero_le_one.trans hx)) hx) hC0
    _ = 2 * C * X := by ring

end GL2WienerIkehara
end
