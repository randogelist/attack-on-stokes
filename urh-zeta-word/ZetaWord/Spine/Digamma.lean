import URHConditional.Spine.Grid
import Mathlib

set_option autoImplicit false
noncomputable section

namespace URHConditional.ZetaWord

open Filter
open scoped Topology

private def psiR (x : ℝ) : ℝ := (Complex.digamma (x : ℂ)).re

private theorem avoid_neg_nat (x : ℝ) (hx : 0 < x) :
    ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
  intro m e
  have he := congrArg Complex.re e
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at he
  linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]

private theorem psiR_one : psiR 1 = -Real.eulerMascheroniConstant := by
  simp only [psiR, Complex.ofReal_one, Complex.digamma_one, Complex.neg_re,
    Complex.ofReal_re]

private theorem psiR_step (x : ℝ) (hx : 0 < x) :
    psiR (x + 1) = psiR x + 1 / x := by
  unfold psiR
  rw [Complex.ofReal_add, Complex.ofReal_one,
    Complex.digamma_apply_add_one _ (avoid_neg_nat x hx),
    Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]

private theorem psiR_eq_deriv (x : ℝ) (hx : 0 < x) :
    psiR x = deriv (Real.log ∘ Real.Gamma) x := by
  have hd : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x :=
    (Complex.differentiableAt_Gamma _ (avoid_neg_nat x hx)).hasDerivAt.real_of_complex
  change psiR x = deriv (fun z => Real.log (Real.Gamma z)) x
  rw [psiR, Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal,
    Complex.div_ofReal_re,
    deriv.log hd.differentiableAt (Real.Gamma_pos_of_pos hx).ne', hd.deriv]

private theorem psiR_mono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    psiR x ≤ psiR y := by
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (Real.log ∘ Real.Gamma) t := by
    intro t ht
    have ht' : 0 < t := ht
    have hG : DifferentiableAt ℝ Real.Gamma t := by
      apply Real.differentiableAt_Gamma
      intro m
      exact ne_of_gt (by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
    exact hG.log (Real.Gamma_pos_of_pos ht').ne'
  rw [psiR_eq_deriv x hx, psiR_eq_deriv y (hx.trans_le hxy)]
  exact (Real.convexOn_log_Gamma.monotoneOn_deriv hd)
    (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (hx.trans_le hxy)) hxy

private theorem psiR_shift_bound (x : ℝ) (hx : 0 < x) (k : ℕ) :
    psiR (x + (k : ℝ)) - psiR x ≤ (k : ℝ) / x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, psiR_step (x + (k : ℝ)) (by positivity), add_div]
    have hle : 1 / (x + (k : ℝ)) ≤ 1 / x :=
      one_div_le_one_div_of_le hx (le_add_of_nonneg_right (by positivity))
    linarith only [ih, hle]

private theorem psiR_shift_zero (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => psiR ((n : ℝ) + 1 + s) - psiR ((n : ℝ) + 1))
      atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
    (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  · filter_upwards with n
    exact sub_nonneg.mpr (psiR_mono ((n : ℝ) + 1) _ (by positivity)
      (le_add_of_nonneg_right hs))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ psiR ((n : ℝ) + 1 + (k : ℝ)) - psiR ((n : ℝ) + 1) :=
        sub_le_sub (psiR_mono ((n : ℝ) + 1 + s) _ (by positivity)
          (add_le_add le_rfl hk.le)) le_rfl
      _ ≤ (k : ℝ) / ((n : ℝ) + 1) := psiR_shift_bound ((n : ℝ) + 1) (by positivity) k
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg k) hn' (by linarith)

private theorem partial_arch (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    (∑ n ∈ Finset.range N, s / (((n : ℝ) + 1) * ((n : ℝ) + 1 + s))) =
      psiR (s + 1) + Real.eulerMascheroniConstant -
        (psiR ((N : ℝ) + 1 + s) - psiR ((N : ℝ) + 1)) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add, psiR_one]
    rw [add_comm (1 : ℝ) s]
    ring
  | succ N ih =>
    have he : s / (((N : ℝ) + 1) * ((N : ℝ) + 1 + s)) =
        1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + s) := by
      have h : 0 < (N : ℝ) + 1 + s := by positivity
      field_simp <;> ring
    rw [Finset.sum_range_succ, ih, he, Nat.cast_succ,
      show (N : ℝ) + 1 + 1 + s = (N : ℝ) + 1 + s + 1 by ring,
      psiR_step ((N : ℝ) + 1 + s) (by positivity),
      psiR_step ((N : ℝ) + 1) (by positivity)]
    ring

/-- The nonnegative series for the exact harmonic correction at any real s ≥ 0. -/
theorem arch_series_nonneg (s : ℝ) (hs : 0 ≤ s) :
    HasSum (fun n : ℕ => s / (((n : ℝ) + 1) * ((n : ℝ) + 1 + s)))
      ((Complex.digamma ((s : ℂ) + 1)).re + Real.eulerMascheroniConstant) := by
  have hp (n : ℕ) : 0 ≤ s / (((n : ℝ) + 1) * ((n : ℝ) + 1 + s)) := by positivity
  apply (hasSum_iff_tendsto_nat_of_nonneg hp _).mpr
  simp_rw [partial_arch s hs]
  have h := (tendsto_const_nhds (x := psiR (s + 1) + Real.eulerMascheroniConstant)).sub
    (psiR_shift_zero s hs)
  simpa only [sub_zero, psiR, Complex.ofReal_add, Complex.ofReal_one] using h

theorem arch_series (s : ℝ) (hs : 1 < s) :
    HasSum (fun n : ℕ => s / (((n : ℝ) + 1) * ((n : ℝ) + 1 + s)))
      ((Complex.digamma ((s : ℂ) + 1)).re + Real.eulerMascheroniConstant) :=
  arch_series_nonneg s (by linarith)

theorem harm_digamma (N : ℕ) :
    (Complex.digamma (((N : ℝ) : ℂ) + 1)).re + Real.eulerMascheroniConstant =
      (URHConditional.harmonic N : ℝ) := by
  have aux (n : ℕ) : psiR ((n : ℝ) + 1) + Real.eulerMascheroniConstant =
      (URHConditional.harmonic n : ℝ) := by
    induction n with
    | zero =>
      have hz : Finset.Icc 1 (0 : ℕ) = ∅ := by decide
      simp [URHConditional.harmonic, hz, psiR_one]
    | succ n ih =>
      have hi : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hout : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      have hstep : URHConditional.harmonic (n + 1) =
          1 / ((n + 1 : ℕ) : ℚ) + URHConditional.harmonic n := by
        unfold URHConditional.harmonic
        rw [hi, Finset.sum_insert hout]
      rw [hstep, Nat.cast_succ, psiR_step ((n : ℝ) + 1) (by positivity)]
      push_cast
      linarith only [ih]
  simpa only [psiR, Complex.ofReal_add, Complex.ofReal_one] using aux N

theorem harm_series (N : ℕ) :
    HasSum (fun n : ℕ => (N : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 1 + N)))
      (URHConditional.harmonic N : ℝ) := by
  rw [← harm_digamma N]
  exact arch_series_nonneg (N : ℝ) (Nat.cast_nonneg N)

end URHConditional.ZetaWord
end
