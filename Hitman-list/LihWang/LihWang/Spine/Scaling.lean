import LihWang.Spine.Normalise
import Mathlib.Algebra.BigOperators.Field

/-! Apply a centered matrix estimate to the normalized deviations X/(r-1). -/

namespace LihWang

def CenteredBound (n k : ℕ) : Prop :=
  ∀ (I : Finset (Fin n)) (U : Fin n → Fin n → ℝ) (r z : ℝ),
    1 ≤ r → 1 ≤ z → (I.card : ℝ) ≤ r →
    (∀ i j, |U i j| ≤ 1) →
    (∀ i, ∑ j, |U i j| ≤ z) →
    (∀ i, ∑ j, U i j = 0) →
    (∀ j, ∑ i ∈ I, U i j = 0) →
    (∀ i, i ∉ I → ∀ j, U i j = 0) →
    |∑ x : Fin k ↪ Fin n, ∑ y : Fin k ↪ Fin n, ∏ a : Fin k, U (x a) (y a)| ≤
      derangementWeight r k *
        (derangementWeight z k * ((∑ i, ∑ j, U i j ^ 2) / (r * z)))

theorem ordered_weighted {n r k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : DS A) (hs : RowSupport A r) (hrn : r ≤ n) (hk : 3 ≤ k) (hkr : k ≤ r)
    (bound : CenteredBound n k) :
    |ordered A k| * (2 * (n : ℝ)) ≤
      (∑ i, ∑ j, X A i j ^ 2) * ((r : ℝ) - 1)^(k-2) *
        (derangementWeight (r : ℝ) k * derangementWeight (2 * (n : ℝ) / (r : ℝ)) k) := by
  have hn : 1 ≤ n := by omega
  have hr : 2 ≤ r := by omega
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrn' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  have hr0 : 0 < (r : ℝ) := by linarith
  have hn0 : 0 < 2 * (n : ℝ) := by linarith
  let M := (r : ℝ) - 1
  let z := 2 * (n : ℝ) / (r : ℝ)
  let U (i j : Fin n) := X A i j / M
  have hM : 0 < M := by unfold M; linarith
  have hz : 1 ≤ z := by
    unfold z
    rw [le_div_iff₀ hr0]
    linarith
  have hrz : (r : ℝ) * z = 2 * (n : ℝ) := by
    unfold z
    rw [mul_comm, div_mul_cancel₀ _ hr0.ne']
  have hentry (i j : Fin n) : |U i j| ≤ 1 := by
    unfold U
    rw [abs_div, abs_of_pos hM, div_le_iff₀ hM, one_mul]
    exact X_abs_le hn hA hs hr i j
  have hrow (i : Fin n) : ∑ j, |U i j| ≤ z := by
    simp only [U, abs_div, abs_of_pos hM]
    unfold z
    rw [← Finset.sum_div, div_le_div_iff₀ hM hr0, mul_comm _ (r : ℝ)]
    calc
      _ ≤ 2 * M * (n : ℝ) := X_row_abs_scaled_le hn hA hs (by omega) i
      _ = _ := by ring
  obtain ⟨I, hcard, hout⟩ := hs
  have hrows (i : Fin n) : ∑ j, U i j = 0 := by
    unfold U
    rw [← Finset.sum_div, X_row_sum hA i, zero_div]
  have hcols (j : Fin n) : ∑ i ∈ I, U i j = 0 := by
    unfold U
    rw [← Finset.sum_div, X_col_sum_on hn hA hout j, zero_div]
  have hoff (i : Fin n) (hi : i ∉ I) (j : Fin n) : U i j = 0 := by
    unfold U
    rw [X_off_rows hn hout hi j, zero_div]
  let B := ∑ x : Fin k ↪ Fin n, ∑ y : Fin k ↪ Fin n, ∏ a : Fin k, U (x a) (y a)
  let Q := ∑ i, ∑ j, U i j ^ 2
  have hu : |B| ≤ derangementWeight (r : ℝ) k *
      (derangementWeight z k * (Q / ((r : ℝ) * z))) :=
    bound I U (r : ℝ) z (by linarith) hz (by exact_mod_cast hcard)
      hentry hrow hrows hcols hoff
  rw [hrz] at hu
  have hscaled : |B| * (2 * (n : ℝ)) ≤
      derangementWeight (r : ℝ) k * (derangementWeight z k * Q) := by
    refine (mul_le_mul_of_nonneg_right hu hn0.le).trans_eq ?_
    rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ hn0.ne']
  have hx (i j : Fin n) : X A i j = M * U i j := by
    unfold U
    rw [mul_comm, div_mul_cancel₀ _ hM.ne']
  have hord : ordered A k = M^k * B := by
    unfold ordered B
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc
      _ = ∏ a : Fin k, M * U (x a) (y a) :=
        Finset.prod_congr rfl (fun a _ => hx (x a) (y a))
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsq : (∑ i, ∑ j, X A i j ^ 2) = M^2 * Q := by
    unfold Q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx i j, mul_pow]
  have hpow : M^k = M^2 * M^(k-2) := by
    rw [← pow_add, show 2 + (k - 2) = k by omega]
  calc
    _ = M^k * (|B| * (2 * (n : ℝ))) := by
      rw [hord, abs_mul, abs_of_nonneg (pow_nonneg hM.le k), mul_assoc]
    _ ≤ M^k * (derangementWeight (r : ℝ) k * (derangementWeight z k * Q)) :=
      mul_le_mul_of_nonneg_left hscaled (pow_nonneg hM.le k)
    _ = _ := by
      rw [hsq, hpow]
      unfold M z
      ring

end LihWang
