import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Match
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Tail
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Fourth

/-!
For Galois fields the two rows have the same lower bound at fourth powers.
The comparisons retain the field and the exponent.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open Filter SplitPNT WX03.Descent Infrastructure
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def fieldLambda (n : ℕ) : ℝ := (LSeries.logMul (fieldRow K) n).re

def FieldFourth (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ((m^4 : ℕ) : ℝ) / 2 - C * ((m^4 : ℕ) : ℝ)^a ≤ riesz (fieldLambda K) (m^4)

theorem splitRow_log :
    (fun n => (LSeries.logMul (splitRow K) n).re) = fieldWeight K := by
  funext n
  have hl : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg n : (0 : ℝ) ≤ n), Complex.ofReal_natCast]
  rw [LSeries.logMul, hl, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, splitRow, fieldWeight, weight]
  split
  · rw [← Complex.ofReal_natCast, Complex.ofReal_re, mul_comm]
  · simp

theorem fieldLambda_nonneg (n : ℕ) : 0 ≤ fieldLambda K n := by
  apply le_trans _ (fieldWeight_le_logMul K n)
  unfold fieldWeight weight
  split
  · rename_i h
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.1.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hn)
  · exact le_rfl

theorem riesz_mono {u v : ℕ → ℝ} (h : ∀ n, u n ≤ v n) (N : ℕ) :
    riesz u N ≤ riesz v N := by
  unfold riesz
  refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h n) ?_
  have hlt : n < N := Finset.mem_range.mp hn
  have hN : 0 < N := by omega
  exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (N : ℝ))).mpr
    (by exact_mod_cast hlt.le))

theorem split_le_field (N : ℕ) :
    riesz (fieldWeight K) N ≤ riesz (fieldLambda K) N :=
  riesz_mono (fieldWeight_le_logMul K) N

theorem fieldFourth_of_fourth {a : ℝ} (h : FourthAt K a) : FieldFourth K a := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with m hm
  exact hm.trans (split_le_field K (m^4))

/-- Subtracting the reading at s+2 from the one at s inserts 1 - n⁻².
A lower bound with this smaller weight suffices without adding back the tail. -/
def pairedLambda (n : ℕ) : ℝ := (1 - ((n : ℝ)^2)⁻¹) * fieldLambda K n

theorem paired_le_field (N : ℕ) :
    riesz (pairedLambda K) N ≤ riesz (fieldLambda K) N := by
  apply riesz_mono
  intro n
  exact mul_le_of_le_one_left (fieldLambda_nonneg K n) (sub_le_self _ (by positivity))

variable [IsGalois ℚ K]

/-- The arithmetic loss is one-sided and of order N^a for every a > 1/2.
No continuation, field completion, GRH or Chebotarev estimate occurs here. -/
theorem riesz_discard {a : ℝ} (ha : 1/2 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      0 ≤ riesz (fieldLambda K) N - riesz (fieldWeight K) N ∧
      riesz (fieldLambda K) N - riesz (fieldWeight K) N ≤ C * (N : ℝ)^a := by
  obtain ⟨C, hC, hc⟩ := prime_match_riesz (field_split_prime_match K) ha
  rw [splitRow_log K] at hc
  refine ⟨C, hC, fun N hN => ⟨sub_nonneg.mpr (split_le_field K N), ?_⟩⟩
  exact (le_abs_self _).trans (hc N hN)

theorem fourth_of_fieldFourth {a : ℝ} (ha : 1/2 < a) (h : FieldFourth K a) :
    FourthAt K a := by
  obtain ⟨B, hB, hb⟩ := h
  obtain ⟨C, hC, hc⟩ := riesz_discard K ha
  refine ⟨B + C, add_nonneg hB hC, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with m hm hm0
  rw [add_mul]
  linarith only [hm, (hc (m^4) (by positivity)).2]

theorem fourth_iff_fieldFourth {a : ℝ} (ha : 1/2 < a) :
    FourthAt K a ↔ FieldFourth K a :=
  ⟨fieldFourth_of_fourth K, fourth_of_fieldFourth K ha⟩

end Secondgen.Admission.OddURH.O02Riesz

end
