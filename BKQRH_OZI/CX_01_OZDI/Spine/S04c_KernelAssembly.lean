import CX_01_OZDI.Spine.S04b_PointwiseKernel

noncomputable section
namespace CX01OZDI

-- R10: generic complex denominator estimate, independent of zeta.
theorem norm_real_sub_imag_ge (a y : ℝ) :
    |a| ≤ ‖(a : ℂ) - (y : ℂ) * Complex.I‖ := by
  have h := Complex.abs_re_le_norm ((a : ℂ) - (y : ℂ) * Complex.I)
  simpa [Complex.sub_re, Complex.mul_re] using h

-- Pointwise estimate using a real square-gap inequality.
theorem kernel_offdiag (b : ℂ) (u v y K : ℝ)
    (hy : 0 < y) (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hgap : u ≤ K * |u-v|) :
    ‖(y : ℂ) * (u : ℂ) * b / ((u-v : ℝ) - (y : ℂ) * Complex.I)‖
      ≤ y * K * ‖b‖ := by
  have hd : ((u-v : ℝ) : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [Complex.sub_im, Complex.mul_im] at hi
    linarith
  have hn := norm_pos_iff.mpr hd
  have hg := norm_real_sub_imag_ge (u-v) y
  have hle := hgap.trans (mul_le_mul_of_nonneg_left hg hK)
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy, abs_of_nonneg hu]
  apply (div_le_iff₀ hn).2
  calc
    y * u * ‖b‖ ≤ y * (K * ‖((u-v : ℝ) : ℂ) - (y : ℂ) * Complex.I‖) * ‖b‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hy.le) (norm_nonneg _)
    _ = _ := by ring

end CX01OZDI

namespace CX01OZDI

-- R11: transport the natural square gap to the real kernel domain.
theorem square_gap_real (n N : ℕ) (hne : n ≠ N) :
    ((n : ℝ) + 1)^2 ≤ ((N : ℝ) + 2) *
      |((n : ℝ) + 1)^2 - ((N : ℝ) + 1)^2| := by
  have h := square_gap n N hne
  rcases le_total ((n + 1)^2) ((N + 1)^2) with hle | hle
  · rw [Nat.sub_eq_zero_of_le hle, zero_add] at h
    have hr : ((n : ℝ) + 1)^2 ≤ ((N : ℝ) + 1)^2 := by exact_mod_cast hle
    rw [abs_of_nonpos (sub_nonpos.mpr hr), neg_sub]
    exact_mod_cast h
  · rw [Nat.sub_eq_zero_of_le hle, add_zero] at h
    have hr : ((N : ℝ) + 1)^2 ≤ ((n : ℝ) + 1)^2 := by exact_mod_cast hle
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    exact_mod_cast h

-- R11: concrete off-diagonal domination in native zero-based indexing.
theorem indexed_kernel_offdiag (b : ℂ) (n N : ℕ) (y : ℝ)
    (hy : 0 < y) (hne : n ≠ N) :
    ‖(y : ℂ) * (((n : ℝ) + 1)^2 : ℝ) * b /
      (((((n : ℝ) + 1)^2 - ((N : ℝ) + 1)^2 : ℝ) : ℂ) -
        (y : ℂ) * Complex.I)‖ ≤ y * ((N : ℝ) + 2) * ‖b‖ := by
  exact kernel_offdiag b (((n : ℝ) + 1)^2) (((N : ℝ) + 1)^2)
    y ((N : ℝ) + 2) hy (sq_nonneg _) (by positivity) (square_gap_real n N hne)

end CX01OZDI

namespace CX01OZDI

-- R12: exact diagonal identity, independent of zeta.
theorem kernel_diagonal (b : ℂ) (u y : ℝ) (hy : 0 < y) :
    (y : ℂ) * (u : ℂ) * b / (-(y : ℂ) * Complex.I) =
      Complex.I * (u : ℂ) * b := by
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hy)
  have hd : -(y : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hyc) Complex.I_ne_zero
  apply (div_eq_iff hd).2
  calc
    (y : ℂ) * (u : ℂ) * b =
        -(y : ℂ) * (u : ℂ) * b * (Complex.I * Complex.I) := by
          rw [Complex.I_mul_I]
          ring
    _ = _ := by ring

noncomputable def boundaryKernel (b : ℕ → ℂ) (N : ℕ) (y : ℝ) (n : ℕ) : ℂ :=
  (y : ℂ) * ((((n : ℝ) + 1)^2 : ℝ) : ℂ) * b n /
    (((((n : ℝ) + 1)^2 - ((N : ℝ) + 1)^2 : ℝ) : ℂ) - (y : ℂ) * Complex.I)

set_option maxHeartbeats 2000000 in
theorem boundaryKernel_diag (b : ℕ → ℂ) (N : ℕ) (y : ℝ) (hy : 0 < y) :
    boundaryKernel b N y N = Complex.I * ((((N : ℝ) + 1)^2 : ℝ) : ℂ) * b N := by
  simpa [boundaryKernel, neg_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using kernel_diagonal (b N) (((N : ℝ) + 1)^2) y hy

theorem boundaryKernel_offdiag (b : ℕ → ℂ) (N n : ℕ) (y : ℝ)
    (hy : 0 < y) (hne : n ≠ N) :
    ‖boundaryKernel b N y n‖ ≤ y * ((N : ℝ) + 2) * ‖b n‖ := by
  exact indexed_kernel_offdiag (b n) n N y hy hne

-- The summability of boundaryKernel is supplied explicitly here; R13 can
-- discharge it by adding a singleton majorant to the off-diagonal bound.
theorem boundaryKernel_tsum_estimate (b : ℕ → ℂ) (N : ℕ) (y : ℝ)
    (hy : 0 < y) (hb : Summable (fun n => ‖b n‖))
    (hk : Summable (boundaryKernel b N y)) :
    ‖(∑' n, boundaryKernel b N y n) -
      Complex.I * ((((N : ℝ) + 1)^2 : ℝ) : ℂ) * b N‖ ≤
      y * ((N : ℝ) + 2) * (∑' n, ‖b n‖) := by
  let c : ℝ := y * ((N : ℝ) + 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hg : Summable (fun n => c * ‖b n‖) := hb.mul_left c
  have he := isolated_tsum_estimate (boundaryKernel b N y) N
    (Complex.I * ((((N : ℝ) + 1)^2 : ℝ) : ℂ) * b N)
    (fun n => c * ‖b n‖) hk hg (boundaryKernel_diag b N y hy)
    (fun n => mul_nonneg hc (norm_nonneg _))
    (fun n hn => boundaryKernel_offdiag b N n y hy hn)
  rw [tsum_mul_left] at he
  exact he

end CX01OZDI

namespace CX01OZDI

-- R13: discharge kernel summability using the off-diagonal majorant
-- plus the actual diagonal norm. Candidate, not kernel checked.
theorem boundaryKernel_summable (b : ℕ → ℂ) (N : ℕ) (y : ℝ)
    (hy : 0 < y) (hb : Summable (fun n => ‖b n‖)) :
    Summable (boundaryKernel b N y) := by
  classical
  let c : ℝ := y * ((N : ℝ) + 2)
  let d : ℝ := ‖boundaryKernel b N y N‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hs : Summable (fun n : ℕ => if n = N then d else 0) :=
    summable_of_ne_finset_zero (s := {N}) (by
      intro n hn
      simp only [Finset.mem_singleton] at hn
      simp [hn])
  have hg : Summable (fun n : ℕ => c * ‖b n‖ + if n = N then d else 0) :=
    (hb.mul_left c).add hs
  have hnorm : Summable (fun n => ‖boundaryKernel b N y n‖) := by
    apply hg.of_nonneg_of_le (fun n => norm_nonneg _)
    intro n
    by_cases hn : n = N
    · subst n
      simp only [if_pos rfl]
      dsimp [d]
      exact le_add_of_nonneg_left (mul_nonneg hc (norm_nonneg _))
    · simp only [if_neg hn, add_zero]
      exact boundaryKernel_offdiag b N n y hy hn
  exact hnorm.of_norm

theorem boundaryKernel_tsum_estimate_of_summable (b : ℕ → ℂ)
    (N : ℕ) (y : ℝ) (hy : 0 < y)
    (hb : Summable (fun n => ‖b n‖)) :
    ‖(∑' n, boundaryKernel b N y n) -
      Complex.I * ((((N : ℝ) + 1)^2 : ℝ) : ℂ) * b N‖ ≤
      y * ((N : ℝ) + 2) * (∑' n, ‖b n‖) :=
  boundaryKernel_tsum_estimate b N y hy hb (boundaryKernel_summable b N y hy hb)

end CX01OZDI
