import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandEuler
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# The arithmetic logarithm at the WX-04 anchor

The finite blocks are differences of ordinary Dirichlet series at 3+w
and at 3. Absolute convergence at 5/2 gives exactly the weighted norm
used in the local Euler estimate.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter
open scoped Topology

/-- Removing the two initial zero terms gives the inclusive cutoff of
the finite prime statistic, including at the first two cutoffs. -/
theorem tendsto_from_two {u : ℕ → ℂ} {t : ℂ} (hu : HasSum u t)
    (h₀ : u 0 = 0) (h₁ : u 1 = 0) :
    Tendsto (fun X => ∑ n ∈ Finset.Icc 2 X, u n) atTop (𝓝 t) := by
  have he (X : ℕ) : ∑ n ∈ Finset.Icc 2 X, u n = ∑ n ∈ Finset.range (X+1), u n := by
    refine Finset.sum_subset (fun n hn =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)) ?_
    intro n hn hout
    have hX := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hlt : n < 2 := lt_of_not_ge (fun h => hout (Finset.mem_Icc.mpr ⟨h, hX⟩))
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact h₀
    · exact h₁
  simp_rw [he]
  exact hu.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

namespace EulerData

variable (E : EulerData)

theorem weight_eq (n : ℕ) :
    E.weight n = ‖LSeries.term E.logCoeff (5/2) n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weight]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have he : (5/2 : ℂ).re = (3 : ℝ) - 1/2 := by norm_num
  rw [weight, LSeries.norm_term_eq, if_neg hn, he, Real.rpow_sub hp,
    Real.rpow_ofNat, Real.rpow_def_of_pos hp, show Real.log n * (1/2) = Real.log n / 2 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem weight_summable (hs : LSeriesSummable E.logCoeff (5/2)) : Summable E.weight := by
  have h : Summable (fun n => ‖LSeries.term E.logCoeff (5/2) n‖) := summable_norm_iff.mpr hs
  exact h.congr (fun n => (E.weight_eq n).symm)

theorem logTerm_eq (w : ℂ) (n : ℕ) :
    E.logTerm w n = LSeries.term E.logCoeff (3+w) n - LSeries.term E.logCoeff 3 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [logTerm]
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he : (n : ℂ)^(-w) = Complex.exp (-w * (Real.log n : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hc, Complex.natCast_log, mul_comm]
  rw [logTerm, ← he, Complex.cpow_neg, LSeries.term_of_ne_zero hn,
    LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hc, Complex.cpow_ofNat]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem block_limit {w : ℂ} (hw : LSeriesSummable E.logCoeff (3+w))
    (h₃ : LSeriesSummable E.logCoeff 3) :
    Tendsto (E.logBlock w) atTop (𝓝 (LSeries E.logCoeff (3+w) - LSeries E.logCoeff 3)) := by
  have ha : HasSum (LSeries.term E.logCoeff (3+w)) (LSeries E.logCoeff (3+w)) :=
    hw.LSeriesHasSum
  have hb : HasSum (LSeries.term E.logCoeff 3) (LSeries E.logCoeff 3) := h₃.LSeriesHasSum
  have ht : HasSum (E.logTerm w) (LSeries E.logCoeff (3+w) - LSeries E.logCoeff 3) :=
    (ha.sub hb).congr_fun (E.logTerm_eq w)
  exact tendsto_from_two ht (by simp [logTerm]) (by simp [logTerm])

end EulerData

end Secondgen.Admission.OddURH.GrandReadout

end
