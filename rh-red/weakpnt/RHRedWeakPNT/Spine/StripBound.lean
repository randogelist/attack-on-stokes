import RHRedWeakPNT.Spine.Continuation
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.TruncatedPerronPsi

/-! A logarithmic bound for a nonprincipal L-function near the line of real
part one. We use a finite Dirichlet sum up to N and a summable Abel tail. -/

namespace RHRedWeakPNT
open Finset

private theorem strip_head_term {u v σ : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hlog : Real.log v * (1 - σ) ≤ 1) :
    u ^ (-σ) ≤ Real.exp 1 * (1 / u) := by
  have hu0 := zero_lt_one.trans_le hu
  have h : Real.log u * (1 - σ) ≤ 1 := by
    by_cases hσ : 0 ≤ 1 - σ
    · exact (mul_le_mul_of_nonneg_right (Real.log_le_log hu0 huv) hσ).trans hlog
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hu)
        (le_of_not_ge hσ)).trans zero_le_one
  calc
    u ^ (-σ) = u ^ (1 - σ) * (1 / u) := by
      rw [one_div, ← Real.rpow_neg_one u, ← Real.rpow_add hu0,
        show 1 - σ + -1 = -σ by ring]
    _ ≤ Real.exp 1 * (1 / u) := by
      rw [Real.rpow_def_of_pos hu0]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (by positivity)

private theorem strip_head {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ)
    (s : ℂ) (hn : 0 < N) (hlog : Real.log (N + 1 : ℝ) * (1 - s.re) ≤ 1) :
    ‖∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod q) * invTerm n s‖ ≤
      Real.exp 1 * (1 + Real.log (N + 1 : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hH : ∑ n ∈ range N, 1 / ((n : ℝ) + 1) ≤ 1 + Real.log N := by
    have h := GlobalTheory.PerronPsi.harm N
    rw [sum_range_succ'] at h
    simpa using h
  calc
    _ ≤ ∑ n ∈ range N, ‖χ ((n + 1 : ℕ) : ZMod q) * invTerm n s‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ range N, Real.exp 1 * (1 / ((n : ℝ) + 1)) := by
      apply sum_le_sum
      intro n hmem
      have hu : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have huv : (n : ℝ) + 1 ≤ (N : ℝ) + 1 :=
        add_le_add (Nat.cast_le.mpr (mem_range.mp hmem).le) le_rfl
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [norm_invTerm]
      exact strip_head_term hu huv hlog
    _ ≤ Real.exp 1 * (1 + Real.log (N + 1 : ℝ)) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact hH.trans (add_le_add le_rfl (Real.log_le_log hN (by linarith)))

private theorem strip_boundary {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (N : ℕ) (s : ℂ) (hs : 1 / 2 < s.re)
    (hq : (q : ℝ) ≤ ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) :
    ‖pref χ N * invTerm N s‖ ≤ 1 := by
  have hN : 1 ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hN0 := zero_lt_one.trans_le hN
  rw [norm_mul, norm_invTerm, Real.rpow_neg hN0.le, ← div_eq_mul_inv,
    div_le_one (Real.rpow_pos_of_pos hN0 s.re)]
  exact (pref_le χ hχ N).trans
    (hq.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)))

private theorem strip_tail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (N : ℕ) (s : ℂ) (hs : 1 / 2 < s.re)
    (hqs : (q : ℝ) * ‖s‖ ≤ ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) :
    ‖∑' i : ℕ, abelTerm χ (i + N) s‖ ≤ 5 := by
  let w (m : ℕ) := 1 / (m : ℝ) ^ (5 / 4 : ℝ)
  have hp : (1 : ℝ) < 5 / 4 := by norm_num
  have hw : Summable w := Real.summable_one_div_nat_rpow.mpr hp
  have hu : Summable (fun i : ℕ => w (i + (N + 1))) :=
    (summable_nat_add_iff (f := w) (N + 1)).mpr hw
  calc
    _ ≤ ∑' i : ℕ, w (i + (N + 1)) := by
      refine tsum_of_norm_bounded hu.hasSum ?_
      intro i
      let y : ℝ := ((i + N : ℕ) : ℝ) + 1
      have hy : 0 < y := by dsimp [y]; positivity
      have hm : (N : ℝ) + 1 ≤ y :=
        add_le_add (Nat.cast_le.mpr (show N ≤ i + N by omega)) le_rfl
      have hfac : (q : ℝ) * ‖s‖ ≤ y ^ (1 / 4 : ℝ) :=
        hqs.trans (Real.rpow_le_rpow (by positivity) hm (by norm_num))
      have hcast : ((i + (N + 1) : ℕ) : ℝ) = y := by
        dsimp [y]
        rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ (q : ℝ) * ‖s‖ * y ^ (-(3 / 2 : ℝ)) := abelTerm_bound χ hχ (i + N) s hs
        _ ≤ y ^ (1 / 4 : ℝ) * y ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = w (i + (N + 1)) := by
          change _ = 1 / ((i + (N + 1) : ℕ) : ℝ) ^ (5 / 4 : ℝ)
          rw [← Real.rpow_add hy, show (1 / 4 : ℝ) + -(3 / 2) = -(5 / 4) by norm_num,
            Real.rpow_neg hy.le, hcast, one_div]
    _ ≤ ∑' m, w m := by
      rw [← hw.sum_add_tsum_nat_add (N + 1)]
      exact le_add_of_nonneg_left (sum_nonneg fun m _ => by dsimp [w]; positivity)
    _ ≤ 5 := (GlobalTheory.PerronPsi.zeta_bound hp).trans (by norm_num)

/-- The same absolute constants work for every nonprincipal character, once
the cutoff dominates the modulus and the height as specified below. -/
theorem strip_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (N : ℕ) (s : ℂ) (hs : 1 / 2 < s.re) (hn : (0 : ℕ) < N)
    (hlog : Real.log (N + 1 : ℝ) * (1 - s.re) ≤ 1)
    (hbig : (q : ℝ) * (1 + ‖s‖) ≤ ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) :
    ‖χ.LFunction s‖ ≤ Real.exp 1 * (1 + Real.log (N + 1 : ℝ)) + 6 := by
  have hq : (q : ℝ) ≤ ((N : ℝ) + 1) ^ (1 / 4 : ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg q) (le_add_of_nonneg_right (norm_nonneg s))).trans hbig
  have hqs : (q : ℝ) * ‖s‖ ≤ ((N : ℝ) + 1) ^ (1 / 4 : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg q)).trans hbig
  have h := abel_continuation χ hχ s hs
  have hsplit : χ.LFunction s =
      (∑ n ∈ range N, abelTerm χ n s) + ∑' i : ℕ, abelTerm χ (i + N) s :=
    h.tsum_eq.symm.trans (h.summable.sum_add_tsum_nat_add N).symm
  rw [hsplit, abel_sum]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) (strip_tail χ hχ N s hs hqs)).trans ?_
  linarith only [strip_head χ N s hn hlog, strip_boundary χ hχ N s hs hq]

end RHRedWeakPNT
