import Mathlib

/-! Abel summation for a nonprincipal character. Index n starts at zero
and corresponds to the positive integer n+1 in the L-series. -/

noncomputable section
namespace RHRedWeakPNT
open Finset Filter Topology

def pref {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range n, χ ((m + 1 : ℕ) : ZMod q)

def invTerm (n : ℕ) (s : ℂ) : ℂ := ((n : ℂ) + 1) ^ (-s)

def abelTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (s : ℂ) : ℂ :=
  pref χ (n + 1) * (invTerm n s - invTerm (n + 1) s)

private theorem full_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (b : ℕ) :
    ∑ m ∈ range q, χ ((b + m + 1 : ℕ) : ZMod q) = 0 := by
  calc
    _ = ∑ n : ZMod q, χ ((b : ZMod q) + n + 1) := by
      refine sum_bij (fun m _ ↦ (m : ZMod q)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      · intro i hi j hj h
        simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
          ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val h
      · intro y _
        exact ⟨y.val, mem_range.mpr y.val_lt, ZMod.natCast_zmod_val y⟩
      · intro i _
        simp only [Nat.cast_add, Nat.cast_one]
    _ = ∑ n : ZMod q, χ n :=
      ((Equiv.addLeft (b : ZMod q)).trans (Equiv.addRight 1)).sum_comp χ
    _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ

/-- Only the last incomplete period contributes. -/
theorem pref_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    ‖pref χ n‖ ≤ (q : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < q
    · unfold pref
      calc
        _ ≤ ∑ m ∈ range n, ‖χ ((m + 1 : ℕ) : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ range n, (1 : ℝ) := sum_le_sum fun _ _ ↦ χ.norm_le_one _
        _ = (n : ℝ) := by simp
        _ ≤ (q : ℝ) := Nat.cast_le.mpr hn.le
    · have hq : 0 < q := NeZero.pos q
      have hcut : pref χ n = pref χ (n - q) := by
        calc
          _ = pref χ (n - q + q) := congrArg (pref χ) (Nat.sub_add_cancel (le_of_not_gt hn)).symm
          _ = pref χ (n - q) := by
            unfold pref
            rw [sum_range_add, full_period χ hχ, add_zero]
      rw [hcut]
      exact ih (n - q) (by omega)

theorem norm_invTerm (n : ℕ) (s : ℂ) :
    ‖invTerm n s‖ = ((n : ℝ) + 1) ^ (-s.re) := by
  have hc : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by simp
  rw [invTerm, hc, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]

/-- The finite identity retains the boundary at N+1. -/
theorem abel_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℂ) :
    ∑ n ∈ Finset.range N, abelTerm χ n s =
      (∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod q) * invTerm n s) -
        pref χ N * invTerm N s := by
  induction N with
  | zero => simp [pref]
  | succ n ih =>
    have hp : pref χ (n + 1) = pref χ n + χ ((n + 1 : ℕ) : ZMod q) := by
      unfold pref
      rw [sum_range_succ]
    rw [sum_range_succ, ih, sum_range_succ, abelTerm, hp]
    ring

private theorem boundary_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ pref χ n * invTerm n s) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hb : Tendsto (fun n : ℕ ↦ (q : ℝ) * ((n : ℝ) + 1) ^ (-s.re)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hs).comp ha).const_mul (q : ℝ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hb
  rw [norm_mul, norm_invTerm]
  exact mul_le_mul_of_nonneg_right (pref_le χ hχ n) (by positivity)

/-- On Re(s)>1 the transformed series has the same limit as the
absolutely convergent Dirichlet series, with no endpoint contribution. -/
theorem abel_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, abelTerm χ n s) atTop (𝓝 (χ.LFunction s)) := by
  have hL : HasSum (fun n : ℕ ↦ χ ((n + 1 : ℕ) : ZMod q) * invTerm n s) (χ.LFunction s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    have h := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
    unfold LSeriesHasSum at h
    rw [← hasSum_nat_add_iff' 1, sum_range_one, LSeries.term_zero, sub_zero] at h
    refine h.congr_fun ?_
    intro n
    simp only [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), invTerm,
      Complex.cpow_neg, div_eq_mul_inv, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
  simp_rw [abel_sum]
  simpa only [sub_zero] using
    hL.tendsto_sum_nat.sub (boundary_zero χ hχ s (zero_lt_one.trans hs))

end RHRedWeakPNT
