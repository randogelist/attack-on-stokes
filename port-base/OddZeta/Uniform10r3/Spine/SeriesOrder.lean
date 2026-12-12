import OddZeta.Uniform10r3.Spine.LocalMinor

/-! The coefficient of degree n has order at least w−nH. This records
the effect of evaluating a series at a variable multiplied by p^H. -/
noncomputable section
namespace UniformOddZeta
open PowerSeries

def SeriesOrder (p : ℕ) (H w : ℤ) (F : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, coeff n F ≠ 0 → w - (n:ℤ)*H ≤ padicValRat p (coeff n F)

namespace SeriesOrder
variable {p : ℕ} [Fact p.Prime] {H u v : ℤ} {F G : PowerSeries ℚ}

theorem weaken (h : SeriesOrder p H u F) (hu : v ≤ u) : SeriesOrder p H v F :=
  fun i hi => (sub_le_sub hu (le_refl ((i:ℤ)*H))).trans (h i hi)

theorem one (p : ℕ) [Fact p.Prime] (H : ℤ) : SeriesOrder p H 0 1 := by
  intro n hn
  by_cases h : n = 0
  · subst n
    simp [padicValRat.one]
  · exact (hn (by rw [coeff_one, if_neg h])).elim

theorem mul (hf : SeriesOrder p H u F) (hg : SeriesOrder p H v G) :
    SeriesOrder p H (u+v) (F*G) := by
  intro n hn
  rw [coeff_mul] at hn ⊢
  refine val_sum_ge _ _ _ ?_ hn
  intro ij hij hne
  have he : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  have hu : coeff ij.1 F ≠ 0 := fun h => hne (by rw [h, zero_mul])
  have hv : coeff ij.2 G ≠ 0 := fun h => hne (by rw [h, mul_zero])
  rw [padicValRat.mul hu hv, ← he, Nat.cast_add, add_mul]
  linarith only [hf _ hu, hg _ hv]

theorem pow (hf : SeriesOrder p H u F) (n : ℕ) :
    SeriesOrder p H ((n:ℤ)*u) (F^n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact one p H
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hf

theorem prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) (w : ι → ℤ)
    (h : ∀ i ∈ s, SeriesOrder p H (w i) (f i)) :
    SeriesOrder p H (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one p H
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem linear (a : ℚ) (hH : u ≤ H) (ha : a ≠ 0 → u ≤ padicValRat p a) :
    SeriesOrder p H u (PowerSeries.C a + X) := by
  intro n hn
  rw [map_add, coeff_C, coeff_X] at hn ⊢
  by_cases h : n = 0
  · subst n
    simpa using ha (by simpa using hn)
  by_cases he : n = 1
  · subst n
    simp only [if_neg h, if_true, zero_add, Nat.cast_one, one_mul, padicValRat.one]
    exact sub_nonpos.mpr hH
  exact (hn (by simp [h, he])).elim

private theorem diff_order (x y : ℚ) (w : ℤ) (hx : x ≠ 0 → w ≤ padicValRat p x)
    (hy : y ≠ 0 → w ≤ padicValRat p y) (hd : x-y ≠ 0) : w ≤ padicValRat p (x-y) := by
  by_cases hx0 : x = 0
  · subst x
    rw [zero_sub, padicValRat.neg]
    exact hy (fun h => hd (by rw [h, sub_zero]))
  by_cases hy0 : y = 0
  · rw [hy0, sub_zero]
    exact hx hx0
  rw [sub_eq_add_neg] at hd ⊢
  exact (le_min (hx hx0) (show w ≤ padicValRat p (-y) by rw [padicValRat.neg]; exact hy hy0)).trans
    (padicValRat.min_le_padicValRat_add hd)

/-- Remove one nonvanishing denominator factor. This is the coefficient
recursion a Fₙ = Gₙ − Fₙ₋₁. -/
theorem remove (a : ℚ) (ha : a ≠ 0) (hH : padicValRat p a ≤ H)
    (h : SeriesOrder p H u (F * (PowerSeries.C a + X))) :
    SeriesOrder p H (u - padicValRat p a) F := by
  intro n
  induction n with
  | zero =>
    intro hf
    have hu := h 0
    rw [mul_add, map_add, coeff_mul_C, coeff_zero_mul_X, add_zero] at hu
    have hv := hu (mul_ne_zero hf ha)
    rw [padicValRat.mul hf ha] at hv
    linarith only [hv]
  | succ n ih =>
    intro hf
    have he : coeff (n+1) (F * (PowerSeries.C a + X)) - coeff n F = coeff (n+1) F * a := by
      rw [mul_add, map_add, coeff_mul_C, coeff_succ_mul_X, add_sub_cancel_right]
    have hv := diff_order (p := p) _ (coeff n F) (u - (↑(n+1:ℕ):ℤ)*H)
      (h (n+1)) (fun hn => by
        rw [Nat.cast_succ, add_mul, one_mul]
        linarith only [ih hn, hH]) (by rw [he]; exact mul_ne_zero hf ha)
    rw [he, padicValRat.mul hf ha] at hv
    linarith only [hv]

end SeriesOrder
end UniformOddZeta
