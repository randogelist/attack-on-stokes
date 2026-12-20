import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Even
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Complex.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/-! The one-sided prefix test and its exact finite kernel in §65. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure

/-- Only indices 1 through N-1 enter the real prefix. -/
def prefixReal (E : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if n = 0 then 0 else (E n).re

def prefixAverage (E : ℕ → ℂ) (N : ℕ) : ℝ :=
  prefixReal E N / (N : ℝ)

def Lower (E : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    -(C * (N : ℝ) ^ ((1 : ℝ)/2 + ε)) ≤ prefixAverage E N

theorem lower_of_halfBound {E : ℕ → ℂ} (h : HalfBound (fun n => (E n).re)) :
    Lower E := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have ht : ∀ n ∈ Finset.range N,
      -(C * (N : ℝ) ^ ((1 : ℝ)/2 + ε)) ≤ (if n = 0 then 0 else (E n).re) := by
    intro n hn'
    by_cases hz : n = 0
    · rw [if_pos hz]
      exact neg_nonpos.mpr (by positivity)
    rw [if_neg hz]
    have hle : (n : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (show n + 1 ≤ N from Finset.mem_range.mp hn')
    have he : 0 ≤ (1 : ℝ)/2 + ε := by positivity
    exact (abs_le.mp ((hbound n).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle he) hC))).1
  have hsum := Finset.sum_le_sum ht
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_comm] at hsum
  exact (le_div_iff₀ hn).2 hsum

/-- A fixed k contributes for precisely the N-k indices in [k,N). -/
private theorem prefix_kernel (v : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ k ∈ Finset.Icc 2 n, v k) =
      ∑ k ∈ Finset.Ico 2 N, ((N : ℝ) - (k : ℝ)) * v k := by
  calc
    _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.Ico 2 N, if k ≤ n then v k else 0 := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hn' := Finset.mem_range.mp hn
      have hf : (Finset.Ico 2 N).filter (fun k => k ≤ n) = Finset.Icc 2 n := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
        omega
      rw [← Finset.sum_filter (s := Finset.Ico 2 N) (p := fun k => k ≤ n) (f := v), hf]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hf : (Finset.range N).filter (fun n => k ≤ n) = Finset.Ico k N := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
      rw [← Finset.sum_filter (s := Finset.range N) (p := fun n => k ≤ n) (f := fun _ => v k),
        hf, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico,
        Nat.cast_sub (Finset.mem_Ico.mp hk).2.le]

/-- The linear weight in (65.5) holds for each cutoff, including the empty sums. -/
theorem prefixAverage_centered (S : AutomorphicData) (d : S.Datum) {M : ℕ → ℂ}
    (h0 : M 0 = 0) (N : ℕ) :
    prefixAverage (centeredPrime S d M) N =
      (∑ k ∈ Finset.Ico 2 N, (1 - (k : ℝ) / (N : ℝ)) * (S.vonMangoldt d k).re) -
        (∑ n ∈ Finset.range N, (M n).re) / (N : ℝ) := by
  have hterm (n : ℕ) :
      (if n = 0 then 0 else (centeredPrime S d M n).re) =
        (∑ k ∈ Finset.Icc 2 n, (S.vonMangoldt d k).re) - (M n).re := by
    by_cases hn : n = 0
    · subst n
      have empty : Finset.Icc 2 (0 : ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
      simp [empty, h0]
    rw [if_neg hn, centeredPrime, Complex.sub_re, Complex.re_sum]
  unfold prefixAverage prefixReal
  simp only [hterm, Finset.sum_sub_distrib]
  rw [prefix_kernel (fun k => (S.vonMangoldt d k).re) N, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hN : 0 < N := (Nat.zero_le k).trans_lt (Finset.mem_Ico.mp hk).2
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mul_comm ((N : ℝ) - (k : ℝ)), mul_div_assoc, sub_div, div_self hN', mul_comm]

#print axioms lower_of_halfBound
#print axioms prefixAverage_centered

#print axioms prefix_kernel

end Secondgen.Admission.OddURH.WX06

end
