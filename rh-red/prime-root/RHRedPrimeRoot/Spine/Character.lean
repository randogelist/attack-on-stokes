import RHRedWeakPNT.Spine.Continuation

/-!
For a nonprincipal character the partial sums are bounded by Q. We use
the same finite Abel estimate twice. The harmonic weight gives an explicit
tail at s = 1. The weight log t / t is a difference of two nonnegative
decreasing weights on [1,∞), so its sums are bounded even at small cutoffs.
-/

noncomputable section
namespace RHRedPrimeRoot

open RHRedWeakPNT Finset Filter
open scoped Topology

private theorem sum_one_to (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ range N, f (n + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun n _ => congrArg f (Nat.add_comm 1 n)

private def weighted {Q : ℕ} (χ : DirichletCharacter ℂ Q) (w : ℕ → ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod Q) * (w n : ℂ)

/-- Subtracting the endpoint leaves a sum of first differences of w. -/
private def abelPart {Q : ℕ} (χ : DirichletCharacter ℂ Q) (w : ℕ → ℝ) (N : ℕ) : ℂ :=
  weighted χ w N - pref χ N * (w N : ℂ)

private theorem abelPart_step {Q : ℕ} (χ : DirichletCharacter ℂ Q) (w : ℕ → ℝ) (n : ℕ) :
    abelPart χ w (n + 1) - abelPart χ w n =
      pref χ (n + 1) * ((w n - w (n + 1) : ℝ) : ℂ) := by
  have hp : pref χ (n + 1) = pref χ n + χ ((n + 1 : ℕ) : ZMod Q) := by
    unfold pref
    rw [sum_range_succ]
  unfold abelPart weighted
  rw [sum_range_succ, hp, Complex.ofReal_sub]
  ring

private theorem abelPart_diff {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) (w : ℕ → ℝ) (hw : Antitone w) {N K : ℕ} (hNK : N ≤ K) :
    ‖abelPart χ w K - abelPart χ w N‖ ≤ (Q : ℝ) * (w N - w K) := by
  refine Nat.le_induction ?_ ?_ K hNK
  · simp
  · intro k _ ih
    have hs : ‖abelPart χ w (k + 1) - abelPart χ w k‖ ≤ (Q : ℝ) * (w k - w (k + 1)) := by
      have hd := sub_nonneg.mpr (hw (Nat.le_succ k))
      rw [abelPart_step, norm_mul, Complex.norm_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (pref_le χ hχ _) hd
    calc
      _ = ‖(abelPart χ w (k + 1) - abelPart χ w k) +
             (abelPart χ w k - abelPart χ w N)‖ := by rw [sub_add_sub_cancel]
      _ ≤ (Q : ℝ) * (w k - w (k + 1)) + (Q : ℝ) * (w N - w k) :=
        (norm_add_le _ _).trans (add_le_add hs ih)
      _ = _ := by ring

private theorem boundary_bound {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) (w : ℕ → ℝ) (N : ℕ) (hw : 0 ≤ w N) :
    ‖pref χ N * (w N : ℂ)‖ ≤ (Q : ℝ) * w N := by
  rw [norm_mul, Complex.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right (pref_le χ hχ N) hw

private theorem weighted_bound {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) (w : ℕ → ℝ) (hw : Antitone w) (N : ℕ) (hn : 0 ≤ w N) :
    ‖weighted χ w N‖ ≤ (Q : ℝ) * w 0 := by
  have hz : abelPart χ w 0 = 0 := by simp [abelPart, weighted, pref]
  have h := abelPart_diff χ hχ w hw (Nat.zero_le N)
  rw [hz, sub_zero] at h
  calc
    _ = ‖abelPart χ w N + pref χ N * (w N : ℂ)‖ := by rw [abelPart, sub_add_cancel]
    _ ≤ (Q : ℝ) * (w 0 - w N) + (Q : ℝ) * w N :=
      (norm_add_le _ _).trans (add_le_add h (boundary_bound χ hχ w N hn))
    _ = _ := by ring

private def recip (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem recip_anti : Antitone recip := by
  intro i j hij
  unfold recip
  exact inv_anti₀ (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl)

/-- The two equal-sized errors are the omitted Abel series and the
finite endpoint. This estimate includes N = 0. -/
theorem character_tail {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1)
    (N : ℕ) :
    ‖(∑ m ∈ Finset.Icc 1 N, χ (m : ZMod Q) / (m : ℂ)) - χ.LFunction 1‖ ≤
      2 * (Q : ℝ) / ((N : ℝ) + 1) := by
  have hlim : Tendsto (abelPart χ recip) atTop (𝓝 (χ.LFunction 1)) := by
    have ht := (abel_continuation χ hχ 1 (by norm_num)).tendsto_sum_nat
    simp_rw [abel_sum] at ht
    change Tendsto (fun n ↦ abelPart χ recip n) atTop _
    simpa only [abelPart, weighted, recip, invTerm, Complex.cpow_neg_one,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using ht
  have htail : ‖χ.LFunction 1 - abelPart χ recip N‖ ≤ (Q : ℝ) * recip N := by
    refine le_of_tendsto (hlim.sub_const (abelPart χ recip N)).norm ?_
    filter_upwards [eventually_ge_atTop N] with K hK
    refine (abelPart_diff χ hχ recip recip_anti hK).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold recip; positivity)) (Nat.cast_nonneg _)
  have heq : (∑ m ∈ Icc 1 N, χ (m : ZMod Q) / (m : ℂ)) = weighted χ recip N := by
    rw [sum_one_to]
    simp only [weighted, recip, Nat.cast_add, Nat.cast_one, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, div_eq_mul_inv]
  rw [heq, norm_sub_rev]
  calc
    _ = ‖(χ.LFunction 1 - abelPart χ recip N) - pref χ N * (recip N : ℂ)‖ := by
      rw [abelPart]
      congr 1
      ring
    _ ≤ (Q : ℝ) * recip N + (Q : ℝ) * recip N :=
      (norm_sub_le _ _).trans (add_le_add htail (boundary_bound χ hχ recip N (by
        unfold recip
        positivity)))
    _ = _ := by unfold recip; ring

private def shiftedLog (n : ℕ) : ℝ := (1 + Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1)

private theorem shiftedLog_anti : Antitone shiftedLog := by
  have aux {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
      (1 + Real.log b) / b ≤ (1 + Real.log a) / a := by
    have ha0 := zero_lt_one.trans_le ha
    have hb0 := ha0.trans_le hab
    have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h
    have h₁ : (Real.log b - Real.log a + 1) * a ≤ b := (le_div_iff₀ ha0).mp (by linarith)
    apply (div_le_div_iff₀ hb0 ha0).mpr
    linarith only [h₁, mul_le_mul_of_nonneg_right hab (Real.log_nonneg ha)]
  intro i j hij
  unfold shiftedLog
  exact aux (by simp) (add_le_add (Nat.cast_le.mpr hij) le_rfl)

/-- Both (1 + log t)/t and 1/t decrease from 1 to 0 on [1,∞). -/
theorem character_log_bound {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ N : ℕ,
      ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod Q) * (Real.log n : ℂ) / (n : ℂ)‖ ≤ C := by
  refine ⟨2 * Q, fun N ↦ ?_⟩
  have heq : (∑ n ∈ Icc 1 N, χ (n : ZMod Q) * (Real.log n : ℂ) / (n : ℂ)) =
      weighted χ shiftedLog N - weighted χ recip N := by
    rw [sum_one_to]
    unfold weighted
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [shiftedLog, recip, Nat.cast_add, Nat.cast_one, Complex.ofReal_div,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
    ring
  have hlog : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by simp)
  have h₁ := weighted_bound χ hχ shiftedLog shiftedLog_anti N (by unfold shiftedLog; positivity)
  have h₂ := weighted_bound χ hχ recip recip_anti N (by unfold recip; positivity)
  rw [heq]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  simp [shiftedLog, recip, two_mul]

end RHRedPrimeRoot
