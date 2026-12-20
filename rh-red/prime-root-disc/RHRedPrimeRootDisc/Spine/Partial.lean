import Mathlib

/-!
Finite partial summation for the two real exponents on the circle.
The first integer strictly beyond x is charged in full. Thereafter the
decreasing weight is bounded by the increment of its antiderivative.
In particular the left estimate also applies when x = 0.
The estimates use only the upper bound on the prefix sums. The public
statements keep the coefficient hypotheses of the disc argument.
-/

namespace RHRedPrimeRootDisc
open Finset

/-- On a positive unit interval the right endpoint is a lower bound for
the mean value of the decreasing weight. The exponent r may be negative. -/
private theorem step_rpow {u r : ℝ} (hu : 0 < u) (hr : r ≠ 0) (hr1 : r < 1) :
    (u + 1) ^ (r - 1) ≤ ((u + 1) ^ r - u ^ r) / r := by
  have hd (t : ℝ) (ht : u ≤ t) :
      HasDerivAt (fun z : ℝ => z ^ r) (r * t ^ (r - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (hu.trans_le ht).ne')
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ r)
    (fun z : ℝ => r * z ^ (r - 1)) (show u < u + 1 by linarith)
    (fun z hz => (hd z hz.1).continuousAt.continuousWithinAt)
    (fun z hz => hd z hz.1.le)
  rw [add_sub_cancel_left, div_one] at he
  rw [← he]
  exact (Real.rpow_le_rpow_of_nonpos (hu.trans ht.1) ht.2.le
    (sub_nonpos.mpr hr1.le)).trans_eq (by field_simp <;> ring)

/-- Retain the nonnegative slack (K n - A n) f n in the induction.
This prevents a boundary loss at the upper endpoint. -/
private theorem telescope {a : ℕ → ℝ} {X Y : ℕ} {K r : ℝ}
    (hXY : X < Y) (hK : 0 ≤ K) (hr : r ≠ 0) (hr1 : r < 1)
    (h : ∀ n : ℕ, X < n → n ≤ Y → (∑ i ∈ Ioc X n, a i) ≤ K * n) :
    (∑ n ∈ Ioc X Y, a n * (n : ℝ) ^ (r - 1)) ≤
      K * (((X : ℝ) + 1) ^ r + ((Y : ℝ) ^ r - ((X : ℝ) + 1) ^ r) / r) := by
  let f (n : ℕ) := (n : ℝ) ^ (r - 1)
  let A (n : ℕ) := ∑ i ∈ Ioc X n, a i
  let S (n : ℕ) := ∑ i ∈ Ioc X n, a i * f i
  let B (n : ℕ) := ((X : ℝ) + 1) ^ r + ((n : ℝ) ^ r - ((X : ℝ) + 1) ^ r) / r
  have slack (n : ℕ) (hn : X < n) (hy : n ≤ Y) : 0 ≤ K * (n : ℝ) - A n :=
    sub_nonneg.mpr (h n hn hy)
  have aux : ∀ n : ℕ, X + 1 ≤ n → n ≤ Y →
      S n + (K * (n : ℝ) - A n) * f n ≤ K * B n := by
    intro n hn
    refine Nat.le_induction ?_ ?_ n hn
    · intro _
      have hv : ((X : ℝ) + 1) * f (X + 1) = ((X : ℝ) + 1) ^ r := by
        have h0 : 0 < (X : ℝ) + 1 := by positivity
        unfold f
        rw [Nat.cast_add, Nat.cast_one, Real.rpow_sub_one h0.ne']
        field_simp <;> ring
      simp only [A, S, B, Nat.Ioc_succ_singleton, sum_singleton, Nat.cast_add, Nat.cast_one,
        sub_self, zero_div, add_zero]
      exact le_of_eq (by linear_combination K * hv)
    · intro m hm ih hmY
      have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmm : m ≤ Y := by omega
      have hA : A (m + 1) = A m + a (m + 1) := sum_Ioc_succ_top (by omega : X ≤ m) a
      have hS : S (m + 1) = S m + a (m + 1) * f (m + 1) :=
        sum_Ioc_succ_top (by omega : X ≤ m) (fun i => a i * f i)
      have hdec : f (m + 1) ≤ f m :=
        Real.rpow_le_rpow_of_nonpos hm0 (Nat.cast_le.mpr (Nat.le_succ m)) (sub_nonpos.mpr hr1.le)
      have hstep : f (m + 1) ≤ (((m : ℝ) + 1) ^ r - (m : ℝ) ^ r) / r := by
        simpa only [f, Nat.cast_add, Nat.cast_one] using step_rpow hm0 hr hr1
      calc
        _ = S m + (K * (m : ℝ) - A m) * f (m + 1) + K * f (m + 1) := by
          rw [hS, hA, Nat.cast_add, Nat.cast_one]
          ring
        _ ≤ S m + (K * (m : ℝ) - A m) * f m + K * f (m + 1) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdec (slack m hm hmm))) le_rfl
        _ ≤ K * B m + K * ((((m : ℝ) + 1) ^ r - (m : ℝ) ^ r) / r) :=
          add_le_add (ih hmm) (mul_le_mul_of_nonneg_left hstep hK)
        _ = _ := by
          unfold B
          rw [Nat.cast_add, Nat.cast_one]
          ring
  have hfn : 0 ≤ f Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hend : S Y ≤ S Y + (K * (Y : ℝ) - A Y) * f Y :=
    le_add_of_nonneg_right (mul_nonneg (slack Y hXY le_rfl) hfn)
  exact hend.trans (aux Y hXY le_rfl)

/-- Evaluate the real prefix bound at integer cutoffs. -/
private theorem at_integers {a : ℕ → ℝ} {x y K : ℝ} (hy : 0 ≤ y)
    (h : ∀ t ∈ Set.Icc x y, (∑ n ∈ Ioc ⌊x⌋₊ ⌊t⌋₊, a n) ≤ K * t) :
    ∀ n : ℕ, ⌊x⌋₊ < n → n ≤ ⌊y⌋₊ → (∑ i ∈ Ioc ⌊x⌋₊ n, a i) ≤ K * n := by
  intro n hn hny
  have hx' : x ≤ (n : ℝ) := (Nat.lt_floor_add_one x).le.trans
    (by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ n from hn))
  have hy' : (n : ℝ) ≤ y := (Nat.cast_le.mpr hny).trans (Nat.floor_le hy)
  simpa only [Nat.floor_natCast] using h (n : ℝ) ⟨hx', hy'⟩

/-- Right semicircle. The estimate survives passage to an infinite upper cutoff. -/
theorem right_sum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x y K s : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (hK : 0 ≤ K) (hs : 0 < s) (hs1 : s < 1)
    (h : ∀ t ∈ Set.Icc x y, (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊t⌋₊, a n) ≤ K * t) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, a n * (n : ℝ) ^ (-1 - s)) ≤
      K * (1 + s) / s * x ^ (-s) := by
  rcases (Nat.floor_mono hxy).eq_or_lt with he | hlt
  · rw [he, Ioc_self, sum_empty]
    positivity
  rw [show (-1 - s : ℝ) = -s - 1 by ring]
  refine (telescope hlt hK (neg_ne_zero.mpr hs.ne') (by linarith)
    (at_integers (hx.le.trans hxy) h)).trans ?_
  calc
    _ = K * (1 + s) / s * ((⌊x⌋₊ : ℝ) + 1) ^ (-s) -
        K * (⌊y⌋₊ : ℝ) ^ (-s) / s := by
      field_simp <;> ring
    _ ≤ K * (1 + s) / s * ((⌊x⌋₊ : ℝ) + 1) ^ (-s) :=
      sub_le_self _ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx (Nat.lt_floor_add_one x).le (neg_nonpos.mpr hs.le))
      (by positivity)

/-- Left semicircle. The proof never evaluates the weight at zero. -/
theorem left_sum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x y K s : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : 0 < y) (hK : 0 ≤ K) (hs : 0 < s) (hs1 : s < 1)
    (h : ∀ t ∈ Set.Icc x y, (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊t⌋₊, a n) ≤ K * t) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, a n * (n : ℝ) ^ (-1 + s)) ≤
      K / s * y ^ s := by
  rcases (Nat.floor_mono hxy).eq_or_lt with he | hlt
  · rw [he, Ioc_self, sum_empty]
    positivity
  rw [show (-1 + s : ℝ) = s - 1 by ring]
  refine (telescope hlt hK hs.ne' hs1 (at_integers hy.le h)).trans ?_
  have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
  calc
    _ = K / s * (⌊y⌋₊ : ℝ) ^ s -
        K * (1 - s) * ((⌊x⌋₊ : ℝ) + 1) ^ s / s := by
      field_simp <;> ring
    _ ≤ K / s * (⌊y⌋₊ : ℝ) ^ s := sub_le_self _ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hy.le) hs.le) (div_nonneg hK hs.le)

end RHRedPrimeRootDisc
