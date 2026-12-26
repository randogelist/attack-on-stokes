import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! Polynomial approximations to log cot(s/2) in the variable cos(s). -/

namespace SteklovOdd

noncomputable def scaleKernel (N : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, Real.cos s ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)

theorem scaleKernel_succ (N : ℕ) :
    scaleKernel (N + 1) = fun s =>
      scaleKernel N s + Real.cos s ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) := by
  funext s
  exact Finset.sum_range_succ _ N

theorem scaleKernel_pi_sub (N : ℕ) (s : ℝ) :
    scaleKernel N (Real.pi - s) = -scaleKernel N s := by
  unfold scaleKernel
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have ho : Odd (2 * j + 1) := ⟨j, rfl⟩
  rw [Real.cos_pi_sub, ho.neg_pow, neg_div]

theorem scaleKernel_antitoneOn (N : ℕ) :
    AntitoneOn (scaleKernel N) (Set.Icc 0 Real.pi) := by
  intro x hx y hy hxy
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy
  refine Finset.sum_le_sum ?_
  intro j _
  have ho : Odd (2 * j + 1) := ⟨j, rfl⟩
  exact div_le_div_of_nonneg_right (ho.pow_le_pow.mpr hc) (Nat.cast_nonneg _)

private theorem hasDerivAt_scaleTerm (N : ℕ) (s : ℝ) :
    HasDerivAt (fun x => Real.cos x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ))
      (-Real.sin s * Real.cos s ^ (2 * N)) s := by
  have hn : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have he : -Real.sin s * Real.cos s ^ (2 * N) =
      (((2 * N + 1 : ℕ) : ℝ) * Real.cos s ^ (2 * N + 1 - 1) * -Real.sin s) /
        ((2 * N + 1 : ℕ) : ℝ) := by
    rw [eq_div_iff hn, Nat.add_sub_cancel]
    ring
  rw [he]
  exact ((Real.hasDerivAt_cos s).pow (2 * N + 1)).div_const _

theorem hasDerivAt_scaleKernel (N : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (scaleKernel N) (-(1 - Real.cos s ^ (2 * N)) / Real.sin s) s := by
  induction N with
  | zero =>
    rw [show scaleKernel 0 = fun _ => 0 by funext x; simp [scaleKernel]]
    simpa using (hasDerivAt_const (x := s) (c := (0 : ℝ)))
  | succ N ih =>
    have hn := (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
    have he : -(1 - Real.cos s ^ (2 * (N + 1))) / Real.sin s =
        -(1 - Real.cos s ^ (2 * N)) / Real.sin s + -Real.sin s * Real.cos s ^ (2 * N) := by
      rw [div_eq_iff hn, add_mul, div_mul_cancel₀ _ hn, Nat.mul_succ, pow_add]
      have hsq : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by
        rw [← Real.sin_sq_add_cos_sq s, add_sub_cancel_left]
      rw [hsq]
      ring
    rw [scaleKernel_succ, he]
    exact ih.add (hasDerivAt_scaleTerm N s)

end SteklovOdd
