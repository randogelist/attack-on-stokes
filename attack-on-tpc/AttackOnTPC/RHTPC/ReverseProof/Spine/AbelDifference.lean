import AttackOnTPC.RHTPC.ReverseProof.Spine.PowerError
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Abel summation with the first Taylor correction isolated

The boundary is kept in the finite formula. After the limit, the correction
series can be treated separately on its larger half-plane of convergence.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

theorem abel_difference_partial {a b : ℕ → ℂ}
    (step : ∀ n : ℕ, 1 ≤ n → a n = b n - b (n-1)) (h0 : b 0 = 0)
    (s : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), LSeries.term a s n) =
      s * (∑ n ∈ Finset.range (N+1), LSeries.term b (s+1) n) +
      (∑ n ∈ Finset.range (N+1), b n * powerError n s) +
      b N * ((N+1:ℕ):ℂ)^(-s) := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    have hstep : LSeries.term a s (N+1) =
        (b (N+1) - b N) * ((N+1:ℕ):ℂ)^(-s) := by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero N), step (N+1) (by omega),
        Nat.add_sub_cancel, Complex.cpow_neg, div_eq_mul_inv]
    have herr : powerError (N+1) s =
        ((N+1:ℕ):ℂ)^(-s) - ((N+1+1:ℕ):ℂ)^(-s) - s*((N+1:ℕ):ℂ)^(-(s+1)) := rfl
    rw [Finset.sum_range_succ (LSeries.term a s) (N+1),
      Finset.sum_range_succ (LSeries.term b (s+1)) (N+1),
      Finset.sum_range_succ (fun n => b n * powerError n s) (N+1), ih,
      hstep, LSeries.term_def₀ h0 (s+1) (N+1), herr]
    ring

theorem abel_difference {a b : ℕ → ℂ} {s : ℂ}
    (step : ∀ n : ℕ, 1 ≤ n → a n = b n - b (n-1)) (h0 : b 0 = 0)
    (ha : LSeriesSummable a s) (hb : LSeriesSummable b (s+1))
    (he : Summable (fun n : ℕ => b n * powerError n s))
    (hl : Tendsto (fun n : ℕ => b n * ((n+1:ℕ):ℂ)^(-s)) atTop (𝓝 0)) :
    LSeries a s = s * LSeries b (s+1) + ∑' n : ℕ, b n * powerError n s := by
  have ha' : HasSum (LSeries.term a s) (LSeries a s) := ha.LSeriesHasSum
  have hb' : HasSum (LSeries.term b (s+1)) (LSeries b (s+1)) := hb.LSeriesHasSum
  have shift := tendsto_add_atTop_nat 1
  have ta := ha'.tendsto_sum_nat.comp shift
  have tb := hb'.tendsto_sum_nat.comp shift
  have te := he.hasSum.tendsto_sum_nat.comp shift
  have tt := ((tb.const_mul s).add te).add hl
  rw [add_zero] at tt
  exact tendsto_nhds_unique ta (tt.congr fun N => (abel_difference_partial step h0 s N).symm)

theorem abel_boundary {b : ℕ → ℂ} {s : ℂ} {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C*(n:ℝ)^k) (hs : (k:ℝ) < s.re) :
    Tendsto (fun n : ℕ => b n * ((n+1:ℕ):ℂ)^(-s)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(s.re - (k:ℝ)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
  have hu := ht.const_mul C
  rw [mul_zero] at hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hs0 : 0 < s.re := (Nat.cast_nonneg (α := ℝ) k).trans_lt hs
    have hle : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
    change ‖b n * ((n+1:ℕ):ℂ)^(-s)‖ ≤ C * (n:ℝ)^(-(s.re - (k:ℝ)))
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.neg_re]
    calc
      _ ≤ C * (n:ℝ)^k * (n:ℝ)^(-s.re) :=
        mul_le_mul (h n hn) (Real.rpow_le_rpow_of_nonpos hp hle (neg_nonpos.mpr hs0.le))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hp,
          show (k:ℝ) + -s.re = -(s.re - (k:ℝ)) by ring]

end AttackOnTPC.RHTPC
