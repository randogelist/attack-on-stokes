import CX_01_OZDI.Spine.S04_MomentRecovery

namespace CX01OZDI

-- Generic summation layer: isolate a distinguished term without any
-- zeta-specific facts. Pointwise kernel bounds are supplied separately.
theorem isolated_tsum_estimate (f : ℕ → ℂ) (N : ℕ) (A : ℂ)
    (g : ℕ → ℝ) (hf : Summable f) (hg : Summable g)
    (hA : f N = A) (hg0 : ∀ j, 0 ≤ g j)
    (hbound : ∀ j, j ≠ N → ‖f j‖ ≤ g j) :
    ‖(∑' j, f j) - A‖ ≤ ∑' j, g j := by
  classical
  let r : ℕ → ℂ := fun j => f j - if j = N then A else 0
  have hsingle : Summable (fun j : ℕ => if j = N then A else 0) :=
    summable_of_ne_finset_zero (s := {N}) (by
      intro j hj
      simp only [Finset.mem_singleton] at hj
      simp [hj])
  have hr : Summable r := hf.sub hsingle
  have hpoint : ∀ j, ‖r j‖ ≤ g j := by
    intro j
    by_cases hj : j = N
    · subst j
      simpa [r, hA] using hg0 N
    · simpa [r, hj] using hbound j hj
  have hnorm : Summable (fun j => ‖r j‖) :=
    hg.of_nonneg_of_le (fun j => norm_nonneg _) hpoint
  have hsum : (∑' j, r j) = (∑' j, f j) - A := by
    rw [show r = fun j => f j - if j = N then A else 0 by rfl,
      hf.tsum_sub hsingle]
    simp
  rw [← hsum]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hpoint hg)

end CX01OZDI
