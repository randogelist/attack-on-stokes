import BUGEAUD_DURAND.WeightedFlowPrelean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
Quantitative King's Court receiver. Absorb the uniform arithmetic constant
K into each sufficiently long depth gap, then interpolate every level.
This replaces a supergeometric block-sum argument by a single geometric
majorant. Source-only prelean; arithmetic occupancy remains explicit.
-/

namespace BugeaudDurand.Contraction

open scoped ENNReal
open BugeaudDurand.WeightedFlow

noncomputable section

theorem BD_weight_pos (h k : ℕ) (u : ℝ) : 0 < weight h k u := by
  unfold weight
  positivity

theorem BD_weight_exponent_add (h k : ℕ) (u v : ℝ) :
    weight h k (u+v) = weight h k u * weight h k v := by
  unfold weight
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  ring

theorem BD_weight_depth_mul {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m) (u : ℝ) :
    weight h m u = weight h k u * weight k m u := by
  unfold weight
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  have he : m-h = (k-h)+(m-k) := by omega
  rw [he, Nat.cast_add]
  congr 1
  ring

theorem BD_weight_zero_pow (n : ℕ) (u : ℝ) :
    weight 0 n u = ((3 : ℝ)^u)^n := by
  unfold weight
  rw [Nat.sub_zero, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]

theorem BD_weight_mono_exponent {h k : ℕ} {u v : ℝ} (hv : v ≤ u) :
    weight h k v ≤ weight h k u := by
  unfold weight
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))

/-- The arithmetic constant can be absorbed by a positive exponent slack
across a sufficiently large chosen stage gap. -/
theorem BD_absorb_constant {h k : ℕ} {u v K P Q : ℝ}
    (hP : 0 ≤ P)
    (hK : K ≤ weight h k (u-v))
    (hstep : weight h k u * Q ≤ K * P) :
    weight h k v * Q ≤ P := by
  apply (mul_le_mul_iff_of_pos_left (BD_weight_pos h k (u-v))).mp
  calc
    _ = weight h k u * Q := by
      rw [← mul_assoc, ← BD_weight_exponent_add]
      congr 2
      ring
    _ ≤ K*P := hstep
    _ ≤ weight h k (u-v)*P := mul_le_mul_of_nonneg_right hK hP

/-- Strictly increasing depths from zero reach every finite level. -/
theorem BD_depth_brackets (D : ℕ → ℕ) (hD : StrictMono D) (h0 : D 0 = 0)
    (n : ℕ) : ∃ j, D j ≤ n ∧ n ≤ D (j+1) := by
  have hge : ∀ j, j ≤ D j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (hD (Nat.lt_succ_self j)))
  have hex : ∃ j, n ≤ D (j+1) := ⟨n,(Nat.le_succ n).trans (hge (n+1))⟩
  let j := Nat.find hex
  refine ⟨j,?_,Nat.find_spec hex⟩
  cases hj : j with
  | zero => rw [h0]; exact Nat.zero_le _
  | succ a =>
    have hlt : a < Nat.find hex := by
      change a < j
      rw [hj]
      exact Nat.lt_succ_self a
    have hmin := Nat.find_min hex hlt
    exact (lt_of_not_ge hmin).le

/-- Terminal scaled collision is at most the initial mass-square bound. -/
theorem BD_terminal_scaled_bound (D : ℕ → ℕ) (hD : StrictMono D) (h0 : D 0 = 0)
    (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (u v K : ℝ) (hbase : C 0 ≤ 1)
    (hgap : ∀ j, K ≤ weight (D j) (D (j+1)) (u-v))
    (hstep : ∀ j, weight (D j) (D (j+1)) u * C (D (j+1)) ≤ K*C (D j)) :
    ∀ j, weight 0 (D j) v * C (D j) ≤ 1 := by
  intro j
  induction j with
  | zero => simpa [h0,weight] using hbase
  | succ j ih =>
    have hs := BD_absorb_constant (hC (D j)) (hgap j) (hstep j)
    calc
      _ = weight 0 (D j) v * (weight (D j) (D (j+1)) v * C (D (j+1))) := by
        rw [BD_weight_depth_mul (Nat.zero_le (D j)) (hD.monotone (Nat.le_succ j))]
        ring
      _ ≤ weight 0 (D j) v * C (D j) :=
        mul_le_mul_of_nonneg_left hs (BD_weight_pos _ _ _).le
      _ ≤ 1 := ih

/-- Interpolate every intermediate prefix using the local weighted block
estimate, not just the retained stage endpoints. -/
theorem BD_all_levels_scaled_bound (D : ℕ → ℕ) (hD : StrictMono D)
    (h0 : D 0 = 0) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (u v K : ℝ) (hvu : v ≤ u) (hK : 0 ≤ K) (hbase : C 0 ≤ 1)
    (hgap : ∀ j, K ≤ weight (D j) (D (j+1)) (u-v))
    (hblock : ∀ j n, D j ≤ n → n ≤ D (j+1) →
      weight (D j) n u * C n ≤ K*C (D j)) :
    ∀ n, weight 0 n v * C n ≤ K := by
  intro n
  obtain ⟨j,hlo,hhi⟩ := BD_depth_brackets D hD h0 n
  have ht := BD_terminal_scaled_bound D hD h0 C hC u v K hbase hgap
    (fun j => hblock j (D (j+1)) (hD.monotone (Nat.le_succ j)) le_rfl) j
  calc
    _ = weight 0 (D j) v * (weight (D j) n v * C n) := by
      rw [BD_weight_depth_mul (Nat.zero_le (D j)) hlo]
      ring
    _ ≤ weight 0 (D j) v * (weight (D j) n u * C n) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (BD_weight_mono_exponent hvu) (hC n))
        (BD_weight_pos _ _ _).le
    _ ≤ weight 0 (D j) v * (K*C (D j)) :=
      mul_le_mul_of_nonneg_left (hblock j n hlo hhi) (BD_weight_pos _ _ _).le
    _ = K*(weight 0 (D j) v * C (D j)) := by ring
    _ ≤ K := by simpa using mul_le_mul_of_nonneg_left ht hK

/-- Exponent slack gives an explicit geometric majorant for the weighted
bad-prefix mass, across all depths. -/
theorem BD_collision_geometric (C : ℕ → ℝ) (s v K : ℝ)
    (hs : s < v) (hscaled : ∀ n, weight 0 n v * C n ≤ K) (n : ℕ) :
    weight 0 n s * C n ≤ K * ((3 : ℝ)^(s-v))^n := by
  have hw := (BD_weight_pos 0 n (v-s))
  apply (mul_le_mul_iff_of_pos_left hw).mp
  calc
    _ = weight 0 n v * C n := by
      rw [← mul_assoc, ← BD_weight_exponent_add]
      congr 2
      ring
    _ ≤ K := hscaled n
    _ = _ := by
      rw [← BD_weight_zero_pow n (s-v)]
      calc
        K = K * weight 0 n 0 := by simp [weight]
        _ = K * (weight 0 n (v-s) * weight 0 n (s-v)) := by
          rw [← BD_weight_exponent_add]
          congr 2
          ring
        _ = _ := by ring

/-- Summability required by the already-precompiled Borel–Cantelli receiver. -/
theorem BD_bad_prefix_majorant_summable (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (s v K : ℝ) (hs : s < v)
    (hscaled : ∀ n, weight 0 n v * C n ≤ K) :
    Summable (fun n => weight 0 n s * C n) := by
  have hρ : (3 : ℝ)^(s-v) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs)
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (BD_weight_pos 0 n s).le (hC n))
    (BD_collision_geometric C s v K hs hscaled)
  exact (summable_geometric_of_lt_one (by positivity) hρ).mul_left K

theorem BD_bad_prefix_majorant_finite (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (s v K : ℝ) (hs : s < v)
    (hscaled : ∀ n, weight 0 n v * C n ≤ K) :
    (∑' n, ENNReal.ofReal (weight 0 n s * C n)) ≠ ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (BD_weight_pos 0 n s).le (hC n))
    (BD_bad_prefix_majorant_summable C hC s v K hs hscaled)]
  exact ENNReal.ofReal_ne_top

#print axioms BD_absorb_constant
#print axioms BD_depth_brackets
#print axioms BD_terminal_scaled_bound
#print axioms BD_all_levels_scaled_bound
#print axioms BD_collision_geometric
#print axioms BD_bad_prefix_majorant_finite

end
end BugeaudDurand.Contraction
