import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.SeriesProduct
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Norms and real correlations of shifted coefficient sequences

An initial block of zeros has no effect on a sum. For two shifts the
common nonzero tail starts at their maximum. The real part of the
Hermitian product is invariant under exchange of its two arguments.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

private theorem sum_after_zero_prefix {f : ℕ → ℝ} {a : ℝ} (m : ℕ)
    (hz : ∀ n, n < m → f n = 0)
    (ht : HasSum (fun n => f (n + m)) a) : HasSum f a := by
  have hp : (∑ n ∈ Finset.range m, f n) = 0 :=
    Finset.sum_eq_zero fun n hn => hz n (Finset.mem_range.mp hn)
  rw [← hasSum_nat_add_iff' m, hp, sub_zero]
  exact ht

theorem shift_norm_hasSum {c : ℕ → ℂ} {B : ℝ}
    (h : HasSum (fun n => ‖c n‖ ^ 2) B) (i : ℕ) :
    HasSum (fun n => ‖shiftCoeff c i n‖ ^ 2) B := by
  refine sum_after_zero_prefix i ?_ ?_
  · intro n hn
    simp [shiftCoeff, not_le.mpr hn]
  · refine h.congr_fun ?_
    intro n
    simp only [shiftCoeff, if_pos (Nat.le_add_left i n), Nat.add_sub_cancel]

theorem shift_diff (c e : ℕ → ℂ) (i n : ℕ) :
    shiftCoeff c i n - shiftCoeff e i n = shiftCoeff (fun k => c k - e k) i n := by
  by_cases h : i ≤ n <;> simp [shiftCoeff, h]

private theorem real_pair_swap (x y : ℂ) : (star x * y).re = (star y * x).re := by
  calc
    (star x * y).re = (star (star x * y)).re := by
      rw [Complex.star_def, Complex.conj_re]
    _ = _ := by rw [star_star_mul]

theorem shift_inner_hasSum {c : ℕ → ℂ} {r : ℝ} (i j : ℕ)
    (h : HasSum (fun n => (star (c n) * c (n + ((i-j)+(j-i)))).re) r) :
    HasSum (fun n => (star (shiftCoeff c i n) * shiftCoeff c j n).re) r := by
  refine sum_after_zero_prefix (max i j) ?_ ?_
  · intro n hn
    rcases lt_max_iff.mp hn with hi | hj
    · simp [shiftCoeff, not_le.mpr hi]
    · simp [shiftCoeff, not_le.mpr hj]
  · refine h.congr_fun ?_
    intro n
    have hi : i ≤ n + max i j := (le_max_left i j).trans (Nat.le_add_left _ _)
    have hj : j ≤ n + max i j := (le_max_right i j).trans (Nat.le_add_left _ _)
    simp only [shiftCoeff, if_pos hi, if_pos hj]
    rcases le_total i j with hij | hji
    · rw [max_eq_right hij, Nat.add_sub_cancel, Nat.sub_eq_zero_of_le hij,
        zero_add, Nat.add_sub_assoc hij]
      exact real_pair_swap _ _
    · rw [max_eq_left hji, Nat.add_sub_cancel, Nat.sub_eq_zero_of_le hji,
        add_zero, Nat.add_sub_assoc hji]

end PrimeRadialHeatIsometry.PrincipalBridge

end
