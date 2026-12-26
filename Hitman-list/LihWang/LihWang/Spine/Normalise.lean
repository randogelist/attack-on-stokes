import LihWang.Spine.Moments

/-! Normalize the counted ordered moments without dividing by the permanent. -/

namespace LihWang

private theorem desc_two_real {n : ℕ} (hn : 2 ≤ n) :
    (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [Nat.descFactorial_succ n 1, Nat.descFactorial_one, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, mul_comm]

private theorem desc_three_real {n : ℕ} (hn : 3 ≤ n) :
    (n.descFactorial 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rw [Nat.descFactorial_succ n 2, Nat.cast_mul, Nat.cast_sub (show 2 ≤ n by omega),
    desc_two_real (show 2 ≤ n by omega)]
  norm_num <;> ring

private theorem quadratic_raw {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 2 ≤ n) (hA : DS A) :
    2 * (n : ℝ) * ((n : ℝ) - 1) * coeff A 2 =
      (J n).permanent * (∑ i, ∑ j, X A i j ^ 2) := by
  have h := coeff_ordered A (by omega) hn
  rw [ordered_two hA, desc_two_real hn,
    show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at h
  rw [← h]
  ring

theorem cycle_quadratic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 2 ≤ n) (hA : DS A) :
    2 * ((n : ℝ) - 1) * coeff A 2 = (n : ℝ) * scale A := by
  have h := quadratic_raw hn hA
  rw [scaled_square_sum (by omega) A] at h
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n by omega)).ne'
  apply mul_left_cancel₀ hn0
  calc
    _ = 2 * (n : ℝ) * ((n : ℝ) - 1) * coeff A 2 := by ring
    _ = (J n).permanent * ((n : ℝ)^2 * variance A) := h
    _ = _ := by unfold scale; ring

theorem cycle_cubic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 3 ≤ n) (hA : DS A) :
    3 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * coeff A 3 =
      2 * (J n).permanent * (∑ i, ∑ j, X A i j ^ 3) := by
  have h := coeff_ordered A (by omega) hn
  rw [ordered_three hA, desc_three_real hn,
    show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at h
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  calc
    _ = coeff A 3 * (6 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by ring
    _ = (J n).permanent * (4 * (∑ i, ∑ j, X A i j ^ 3)) := h
    _ = _ := by ring

/-- Keep the first two factors exact. Each remaining factor is at least n-r+1. -/
theorem desc_lower {n r k : ℕ} (hrn : r ≤ n) (hk : 2 ≤ k) (hkr : k ≤ r) :
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (r : ℝ) + 1)^(k - 2) ≤
      (n.descFactorial k : ℝ) := by
  have hrn' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  have hb : 0 ≤ (n : ℝ) - (r : ℝ) + 1 := by linarith
  suffices aux : ∀ j : ℕ, j + 2 ≤ r →
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (r : ℝ) + 1)^j ≤
        (n.descFactorial (j + 2) : ℝ) by
    simpa only [Nat.sub_add_cancel hk] using aux (k - 2) (by omega)
  intro j
  induction j with
  | zero =>
      intro _
      exact le_of_eq (by rw [pow_zero, mul_one, desc_two_real (show 2 ≤ n by omega)])
  | succ j ih =>
      intro hj
      have hjn : j + 2 ≤ n := by omega
      have hjr : ((j + 2 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by
        exact_mod_cast (show j + 2 + 1 ≤ r by omega)
      have hfactor : (n : ℝ) - (r : ℝ) + 1 ≤ (n : ℝ) - ((j + 2 : ℕ) : ℝ) := by
        linarith only [hjr]
      rw [show j.succ + 2 = (j + 2) + 1 by omega, Nat.descFactorial_succ n (j + 2),
        Nat.cast_mul, Nat.cast_sub hjn, pow_succ, ← mul_assoc, mul_comm _ (n.descFactorial (j + 2) : ℝ)]
      exact mul_le_mul (ih (by omega)) hfactor hb (Nat.cast_nonneg _)

theorem weighted_of_ordered {n r k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : DS A) (hrn : r ≤ n) (hk : 3 ≤ k) (hkr : k ≤ r)
    (ho : |ordered A k| * (2 * (n : ℝ)) ≤
      (∑ i, ∑ j, X A i j ^ 2) * ((r : ℝ) - 1)^(k-2) *
        (derangementWeight (r : ℝ) k * derangementWeight (2 * (n : ℝ) / (r : ℝ)) k)) :
    |coeff A k| * ((k.factorial : ℝ) * (n : ℝ) *
      ((n : ℝ) - (r : ℝ) + 1)^(k-2)) ≤
      coeff A 2 * ((r : ℝ) - 1)^(k-2) *
        (derangementWeight (r : ℝ) k * derangementWeight (2 * (n : ℝ) / (r : ℝ)) k) := by
  have hn : 2 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < 2 * (n : ℝ) * ((n : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  have hq := quadratic_raw hn hA
  have hd := desc_lower hrn (show 2 ≤ k by omega) hkr
  have habs : |coeff A k| * ((k.factorial : ℝ) * (n.descFactorial k : ℝ)) =
      (J n).permanent * |ordered A k| := by
    have h := congrArg (fun x : ℝ => |x|) (coeff_ordered A (by omega) (hkr.trans hrn))
    change |coeff A k * ((k.factorial : ℝ) * (n.descFactorial k : ℝ))| =
      |(J n).permanent * ordered A k| at h
    rw [abs_mul, abs_mul (J n).permanent, abs_of_nonneg (uniform_nonneg n),
      abs_of_nonneg (show 0 ≤ (k.factorial : ℝ) * (n.descFactorial k : ℝ) by positivity)] at h
    exact h
  let M := ((r : ℝ) - 1)^(k-2)
  let W := derangementWeight (r : ℝ) k * derangementWeight (2 * (n : ℝ) / (r : ℝ)) k
  refine le_of_mul_le_mul_left ?_ hp
  calc
    _ = (2 * (n : ℝ) * |coeff A k| * (k.factorial : ℝ)) *
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (r : ℝ) + 1)^(k-2)) := by ring
    _ ≤ (2 * (n : ℝ) * |coeff A k| * (k.factorial : ℝ)) * (n.descFactorial k : ℝ) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (|coeff A k| * ((k.factorial : ℝ) * (n.descFactorial k : ℝ))) *
          (2 * (n : ℝ)) := by ring
    _ = (J n).permanent * (|ordered A k| * (2 * (n : ℝ))) := by rw [habs, mul_assoc]
    _ ≤ (J n).permanent * ((∑ i, ∑ j, X A i j ^ 2) * M * W) :=
      mul_le_mul_of_nonneg_left ho (uniform_nonneg n)
    _ = ((J n).permanent * (∑ i, ∑ j, X A i j ^ 2)) * M * W := by ring
    _ = _ := by rw [← hq]; unfold M W; ring

end LihWang
