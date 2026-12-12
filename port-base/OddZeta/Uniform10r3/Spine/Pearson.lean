import OddZeta.Uniform10r3.Spine.Hankel

/-!
The Pearson shift in the equal-endpoint case of the uniform odd-zeta draft.
Here G is defined directly as the quotient of products. The polynomial identity
after clearing its denominators holds everywhere, including at the poles.
-/

noncomputable section
namespace UniformOddZeta

theorem D_succ (b : ℕ) (x : ℝ) :
    D (b + 1) x = D b x * ((x - (↑(b + 1) : ℝ)) * (x + (↑(b + 1) : ℝ))) := by
  simp only [D, Finset.prod_range_succ, mul_assoc]

theorem D_shift (b : ℕ) (x : ℝ) :
    D b (x + 1) * (x - (b : ℝ)) = D b x * (x + (b : ℝ) + 1) := by
  induction b with
  | zero => simp [D, mul_comm]
  | succ b ih =>
    rw [D_succ, D_succ]
    push_cast
    linear_combination ((x + (b : ℝ) + 2) * (x - ((b : ℝ) + 1))) * ih

theorem D_pos (b : ℕ) (x : ℝ) (hx : (b : ℝ) < x) : 0 < D b x := by
  induction b with
  | zero => simpa [D] using hx
  | succ b ih =>
    rw [D_succ]
    have hb : (b : ℝ) < (↑(b + 1) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self b
    have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hx
    exact mul_pos (ih (hb.trans hx)) (mul_pos (sub_pos.mpr hx) (by positivity))

def pearsonA (r t : ℕ) (x : ℝ) : ℝ :=
  (x + (M t : ℝ) + 1) ^ r * (x - (poleEnd t : ℝ)) ^ cutoff r

def pearsonG (r t : ℕ) (x : ℝ) : ℝ :=
  D (M t) x ^ r / D (poleEnd t) x ^ cutoff r

theorem weight_eq_pearson (r t : ℕ) (x : ℝ) :
    weight r t x = x * pearsonG r t x := by
  unfold weight pearsonG
  rw [mul_div_assoc]

/-- Reflection contributes no sign because r and the cutoff have the same parity. -/
theorem pearsonA_reflect (r t : ℕ) (x : ℝ) :
    pearsonA r t (-x - 1) =
      (x - (M t : ℝ)) ^ r * (x + (poleEnd t : ℝ) + 1) ^ cutoff r := by
  have hs : (-1 : ℝ) ^ r * (-1 : ℝ) ^ cutoff r = 1 := by
    rw [← pow_add, show r + cutoff r = 2 * (r + width r + 1) by unfold cutoff; omega,
      pow_mul]
    norm_num
  unfold pearsonA
  rw [show -x - 1 + (M t : ℝ) + 1 = (-1) * (x - (M t : ℝ)) by ring,
    show -x - 1 - (poleEnd t : ℝ) = (-1) * (x + (poleEnd t : ℝ) + 1) by ring,
    mul_pow, mul_pow]
  calc
    _ = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ cutoff r) *
        ((x - (M t : ℝ)) ^ r * (x + (poleEnd t : ℝ) + 1) ^ cutoff r) := by ring
    _ = _ := by rw [hs, one_mul]

theorem pearson_cross (r t : ℕ) (x : ℝ) :
    D (M t) (x + 1) ^ r * pearsonA r t (-x - 1) * D (poleEnd t) x ^ cutoff r =
      D (M t) x ^ r * pearsonA r t x * D (poleEnd t) (x + 1) ^ cutoff r := by
  have hm := congrArg (fun v : ℝ => v ^ r) (D_shift (M t) x)
  have ha := congrArg (fun v : ℝ => v ^ cutoff r) (D_shift (poleEnd t) x)
  simp only [mul_pow] at hm ha
  rw [pearsonA_reflect]
  unfold pearsonA
  calc
    _ = (D (M t) (x + 1) ^ r * (x - (M t : ℝ)) ^ r) *
        (D (poleEnd t) x ^ cutoff r * (x + (poleEnd t : ℝ) + 1) ^ cutoff r) := by ring
    _ = _ := by rw [hm, ← ha]; ring

theorem pearson_shift (r t : ℕ) (x : ℝ) (hx : (M t : ℝ) < x) :
    pearsonG r t (x + 1) * pearsonA r t (-x - 1) =
      pearsonG r t x * pearsonA r t x := by
  have hp : (poleEnd t : ℝ) ≤ (M t : ℝ) := by
    exact_mod_cast (show poleEnd t ≤ M t by unfold poleEnd M; omega)
  have h₀ := D_pos (poleEnd t) x (hp.trans_lt hx)
  have h₁ := D_pos (poleEnd t) (x + 1) (by linarith only [hx, hp])
  unfold pearsonG
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact (div_eq_div_iff (pow_ne_zero _ h₁.ne') (pow_ne_zero _ h₀.ne')).mpr
    (pearson_cross r t x)

theorem weight_pearson_shift (r t : ℕ) (x : ℝ) (hx : (M t : ℝ) < x) :
    weight r t (x + 1) * pearsonA r t (-x - 1) * x =
      weight r t x * pearsonA r t x * (x + 1) := by
  rw [weight_eq_pearson, weight_eq_pearson]
  linear_combination (x * (x + 1)) * pearson_shift r t x hx

def pearsonPrimitive (r t : ℕ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  pearsonG r t x * pearsonA r t (-x) * H ((x - 1 / 2) ^ 2)

def pearsonDifference (r t : ℕ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  (pearsonA r t x * H ((x + 1 / 2) ^ 2) -
    pearsonA r t (-x) * H ((x - 1 / 2) ^ 2)) / x

theorem weight_pearson_difference (r t : ℕ) (H : ℝ → ℝ) (x : ℝ)
    (hx : (M t : ℝ) < x) :
    weight r t x * pearsonDifference r t H x =
      pearsonPrimitive r t H (x + 1) - pearsonPrimitive r t H x := by
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hx
  unfold pearsonPrimitive pearsonDifference
  rw [show -(x + 1) = -x - 1 by ring,
    show x + 1 - 1 / 2 = x + 1 / 2 by ring, pearson_shift r t x hx, weight_eq_pearson]
  field_simp <;> ring

theorem pearson_boundary (r t : ℕ) (H : ℝ → ℝ) (hr : 0 < r) :
    pearsonPrimitive r t H ((M t : ℝ) + 1) = 0 := by
  unfold pearsonPrimitive pearsonA
  rw [show -((M t : ℝ) + 1) + (M t : ℝ) + 1 = 0 by ring, zero_pow hr.ne']
  simp

/-- Before differentiating or taking an infinite sum, the finite sum has an
exact endpoint formula for all positive real starts to the right of M. -/
theorem pearson_finite (r t : ℕ) (H : ℝ → ℝ) (x : ℝ) (hx : (M t : ℝ) < x) (n : ℕ) :
    (∑ j ∈ Finset.range n,
      weight r t (x + (j : ℝ)) * pearsonDifference r t H (x + (j : ℝ))) =
      pearsonPrimitive r t H (x + (n : ℝ)) - pearsonPrimitive r t H x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (M t : ℝ) < x + (n : ℝ) := by
      exact lt_of_lt_of_le hx (le_add_of_nonneg_right (Nat.cast_nonneg n))
    rw [Finset.sum_range_succ, ih, weight_pearson_difference r t H _ hn,
      Nat.cast_succ, ← add_assoc x (n : ℝ) 1]
    abel

end UniformOddZeta
