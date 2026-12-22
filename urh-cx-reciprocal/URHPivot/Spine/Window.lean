import URHPivot.Spine.Words
import Mathlib

/-! Rational stability on a window starting at or above three times its length. -/
set_option autoImplicit false

namespace URHConditional.Pivot

private theorem window_add {n : ℕ} (A B : MatQ n) (v : Fin n → ℚ) :
    form (fun i j => A i j + B i j) v = form A v + form B v := by
  simp only [form, mul_add, add_mul, Finset.sum_add_distrib]

private theorem window_rank {n : ℕ} (d v : Fin n → ℚ) (p : ℚ) (hp : 0 ≤ p) :
    0 ≤ form (fun i j => p * d i * d j) v := by
  have h : form (fun i j => p * d i * d j) v = p * (∑ i, v i * d i)^2 := by
    unfold form
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  exact mul_nonneg hp (sq_nonneg _)

private theorem window_guard {n : ℕ} (A : MatQ n) (B r : ℚ) (hb : 0 ≤ B)
    (hr : (n : ℚ) * B < r) (ha : ∀ i j, |A i j| ≤ B) :
    Positive (fun i j => A i j + if i = j then r else 0) := by
  intro v hv
  have hs : 0 < ∑ i, (v i)^2 := by
    have hex : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun k _ => sq_nonneg (v k))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hpair (i j : Fin n) :
      -(B / 2) * ((v i)^2 + (v j)^2) ≤ v i * A i j * v j := by
    have hx : |v i * A i j * v j| ≤ B / 2 * ((v i)^2 + (v j)^2) := by
      rw [abs_mul, abs_mul]
      calc
        _ ≤ |v i| * B * |v j| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ha i j) (abs_nonneg _)) (abs_nonneg _)
        _ = B / 2 * (2 * |v i| * |v j|) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    rw [neg_mul]
    exact (abs_le.mp hx).1
  have hsum : (∑ i, ∑ j, ((v i)^2 + (v j)^2)) =
      2 * (n : ℚ) * ∑ i, (v i)^2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hl : -((n : ℚ) * B) * (∑ i, (v i)^2) ≤ form A v := by
    calc
      _ = -(B / 2) * (∑ i, ∑ j, ((v i)^2 + (v j)^2)) := by rw [hsum]; ring
      _ ≤ form A v := by
        simp only [form, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have hd : form (fun i j : Fin n => if i = j then r else 0) v =
      r * ∑ i, (v i)^2 := by
    unfold form
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · change v i * (if i = i then r else 0) * v i = r * v i ^ 2
      rw [if_pos rfl]
      ring
    · intro j _ hji
      change v i * (if i = j then r else 0) * v j = 0
      rw [if_neg (Ne.symm hji), mul_zero, zero_mul]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  rw [window_add A (fun i j => if i = j then r else 0) v, hd]
  have hh := mul_lt_mul_of_pos_right hr hs
  linarith only [hl, hh]

private theorem window_entry (N x y p u w : ℚ) (hn : 0 < N)
    (hx : 3*N ≤ x) (hy : 3*N ≤ y) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : |u| ≤ 1 / (4*N)^2) (hw : |w| ≤ 1 / (4*N)^2) :
    |(u+w - p * (1/x) * (1/y)) / (x+y+1)| ≤ 1 / (24*N^3) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hprod : p * (1/x) * (1/y) ≤ 1/(3*N) * (1/(3*N)) := by
    calc
      _ ≤ 1 * (1/(3*N)) * (1/(3*N)) := by
        exact mul_le_mul (mul_le_mul hp' (one_div_le_one_div_of_le (by positivity) hx)
          (by positivity) (by norm_num)) (one_div_le_one_div_of_le (by positivity) hy)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hnn : 0 ≤ p * (1/x) * (1/y) := by positivity
  have hb : |u+w - p * (1/x) * (1/y)| ≤
      1 / (4*N)^2 + 1 / (4*N)^2 + 1/(3*N) * (1/(3*N)) := by
    rw [abs_le] at hu hw ⊢
    constructor <;> linarith
  rw [abs_div, abs_of_pos (by linarith : 0 < x+y+1)]
  calc
    _ ≤ |u+w - p * (1/x) * (1/y)| / (6*N) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    _ ≤ (1 / (4*N)^2 + 1 / (4*N)^2 + 1/(3*N) * (1/(3*N))) / (6*N) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ _ := by field_simp <;> nlinarith

theorem window_positive {n : ℕ} (a : Fin n → ℕ) (s t : Fin n → ℚ) (p : ℚ)
    (hn : 8 ≤ n) (ha : ∀ i, 3*n ≤ a i) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : ∀ i, |s i - (t i + p / (5 + (a i : ℚ)))| ≤ 1 / ((4 : ℚ)*n)^2)
    (ht : ∀ v : Fin n → ℚ, 0 ≤ form
      (fun i j => (t i + t j) / (11 + (a i : ℚ) + (a j : ℚ))) v) :
    Positive (fun i j => (s i + s j) / (11 + (a i : ℚ) + (a j : ℚ)) +
      if i = j then (((4 : ℚ)*n)⁻¹)^2 else 0) := by
  have hn0 : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  let x (i : Fin n) : ℚ := 5 + (a i : ℚ)
  let d (i : Fin n) : ℚ := 1 / x i
  let e (i : Fin n) : ℚ := s i - (t i + p / x i)
  let R : MatQ n := fun i j => (e i + e j - p * d i * d j) / (x i + x j + 1)
  let T : MatQ n := fun i j => (t i + t j) / (11 + (a i : ℚ) + (a j : ℚ))
  let U : MatQ n := fun i j => p * d i * d j
  let r : ℚ := (((4 : ℚ)*n)⁻¹)^2
  let W : MatQ n := fun i j => R i j + if i = j then r else 0
  have hx (i : Fin n) : 3 * (n : ℚ) ≤ x i := by
    have hi : 3 * (n : ℚ) ≤ (a i : ℚ) := by exact_mod_cast ha i
    dsimp only [x]
    linarith
  have hw : Positive W := by
    apply window_guard R (1 / (24 * (n : ℚ)^3)) r (by positivity)
    · dsimp only [r]
      rw [inv_pow]
      field_simp <;> nlinarith
    · intro i j
      exact window_entry n (x i) (x j) p (e i) (e j) hn0 (hx i) (hx j) hp hp'
        (he i) (he j)
  have hmat : (fun i j : Fin n => (s i + s j) / (11 + (a i : ℚ) + (a j : ℚ)) +
      if i = j then (((4 : ℚ)*n)⁻¹)^2 else 0) =
      (fun i j => T i j + (U i j + W i j)) := by
    funext i j
    have hi : 0 < x i := by linarith [hx i]
    have hj : 0 < x j := by linarith [hx j]
    have hden : 11 + (a i : ℚ) + (a j : ℚ) = x i + x j + 1 := by
      dsimp only [x]
      ring
    have hdec : (s i + s j) / (11 + (a i : ℚ) + (a j : ℚ)) =
        T i j + (U i j + R i j) := by
      dsimp only [T, U, R, e, d]
      rw [hden]
      have hpos : 0 < x i + x j + 1 := by positivity
      field_simp [hi.ne', hj.ne', hpos.ne'] <;> ring
    rw [hdec]
    dsimp only [W, r]
    ring
  rw [hmat]
  intro v hv
  rw [window_add T (fun i j => U i j + W i j) v, window_add U W v]
  exact add_pos_of_nonneg_of_pos (ht v)
    (add_pos_of_nonneg_of_pos (window_rank d v p hp) (hw v hv))

#print axioms window_positive

end URHConditional.Pivot
