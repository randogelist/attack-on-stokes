import URHFive.Spine.Fraction

/-! E03 and E04. Finite rational Jacobi inversion and signed GP entries. -/
set_option autoImplicit false

namespace URHFive

open Matrix

def K (a m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j => 1 / ((a : ℚ) + (i.val : ℚ) + (j.val : ℚ))

def R (a m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  fun l i => coeff a l.val i.val

def weights (a m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  diagonal (fun l : Fin m => (a : ℚ) + 2 * (l.val : ℚ))

def B (a m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  (R a m)ᵀ * weights a m * R a m

theorem K_symm (a m : ℕ) : (K a m)ᵀ = K a m := by
  ext i j
  simp only [transpose_apply, K]
  rw [add_right_comm (a : ℚ)]

theorem B_symm (a m : ℕ) : (B a m)ᵀ = B a m := by
  simp only [B, weights, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]

private theorem R_zero (a m : ℕ) (l i : Fin m) (h : l < i) : R a m l i = 0 := by
  have hh : l.val < i.val := h
  simp [R, coeff, Nat.choose_eq_zero_of_lt hh]

private theorem rk_entry (a m : ℕ) (ha : 0 < a) (l j : Fin m) :
    (R a m * K a m) l j = frac a l.val ((a : ℚ) + (j.val : ℚ)) := by
  let f : ℕ → ℚ := fun i => coeff a l.val i / ((a : ℚ) + (j.val : ℚ) + (i : ℚ))
  calc
    _ = ∑ i : Fin m, f i.val := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [f, R, K, mul_one_div]
      rw [add_right_comm (a : ℚ)]
    _ = ∑ i ∈ Finset.range m, f i := (Finset.sum_range f).symm
    _ = ∑ i ∈ Finset.range (l.val + 1), f i := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt l.isLt)) ?_
      intro i _ hi
      have h : l.val < i := by simp only [Finset.mem_range] at hi; omega
      simp [f, coeff, Nat.choose_eq_zero_of_lt h]
    _ = _ := jacobi_fraction a l.val ha _ (by positivity)

private theorem frac_vanish (a l i : ℕ) (hi : i < l) :
    frac a l ((a : ℚ) + (i : ℚ)) = 0 := by
  unfold frac
  have hz : (∏ j ∈ Finset.range l, ((a : ℚ) + i - a - j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by ring)
  rw [hz, zero_div]

private theorem frac_diag (a l : ℕ) (ha : 0 < a) :
    coeff a l l * frac a l ((a : ℚ) + (l : ℚ)) = 1 / ((a : ℚ) + 2 * (l : ℚ)) := by
  have hn : (∏ j ∈ Finset.range l, ((a : ℚ) + l - a - j)) = (l.factorial : ℚ) := by
    calc
      _ = ((l.descFactorial l : ℕ) : ℚ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Nat.cast_sub (Finset.mem_range.mp hj).le]
        ring
      _ = _ := by simp [Nat.descFactorial_eq_factorial_mul_choose]
  have hd : (∏ j ∈ Finset.range l, ((a : ℚ) + l + j)) =
      coeff a l l * (l.factorial : ℚ) := by
    calc
      _ = (((a + l).ascFactorial l : ℕ) : ℚ) := by
        rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
        simp only [Nat.cast_add]
      _ = _ := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose',
          show a + l + l - 1 = l + l + a - 1 by omega]
        simp [coeff, mul_comm]
  have hp : (0 : ℚ) < ∏ j ∈ Finset.range l, ((a : ℚ) + l + j) :=
    Finset.prod_pos fun _ _ => by positivity
  unfold frac
  rw [hn, Finset.prod_range_succ, ← mul_div_assoc, ← hd]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  ring

private def tri (a m : ℕ) (d : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  R a m * diagonal d * (R a m * K a m)ᵀ

private theorem tri_entry (a m : ℕ) (ha : 0 < a) (d : Fin m → ℚ) (l r : Fin m) :
    tri a m d l r = ∑ i : Fin m, R a m l i * d i * frac a r.val ((a : ℚ) + i.val) := by
  unfold tri
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, transpose_apply, rk_entry a m ha]

private theorem tri_zero (a m : ℕ) (ha : 0 < a) (d : Fin m → ℚ)
    (l r : Fin m) (h : l < r) : tri a m d l r = 0 := by
  rw [tri_entry a m ha]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : l < i
  · rw [R_zero a m l i hi, zero_mul, zero_mul]
  · have hir : i < r := lt_of_le_of_lt (le_of_not_gt hi) h
    rw [frac_vanish a r.val i.val hir, mul_zero]

private theorem tri_diag (a m : ℕ) (ha : 0 < a) (d : Fin m → ℚ) (r : Fin m) :
    tri a m d r r = d r / ((a : ℚ) + 2 * r.val) := by
  rw [tri_entry a m ha, Finset.sum_eq_single r]
  · change coeff a r.val r.val * d r * _ = _
    rw [mul_comm _ (d r), mul_assoc, frac_diag a r.val ha, mul_one_div]
  · intro i _ hir
    rcases lt_or_gt_of_ne hir with hi | hi
    · rw [frac_vanish a r.val i.val hi, mul_zero]
    · rw [R_zero a m r i hi, zero_mul, zero_mul]
  · simp

private theorem tri_one (a m : ℕ) :
    tri a m (fun _ => 1) = R a m * K a m * (R a m)ᵀ := by
  unfold tri
  rw [show diagonal (fun _ : Fin m => (1 : ℚ)) = 1 from rfl, Matrix.mul_one,
    transpose_mul, K_symm, Matrix.mul_assoc]

theorem jacobi_orthogonal (a m : ℕ) (ha : 0 < a) :
    R a m * K a m * (R a m)ᵀ =
      diagonal (fun r : Fin m => 1 / ((a : ℚ) + 2 * (r.val : ℚ))) := by
  have hs : (tri a m (fun _ => 1))ᵀ = tri a m (fun _ => 1) := by
    rw [tri_one]
    simp only [transpose_mul, transpose_transpose, K_symm, Matrix.mul_assoc]
  rw [← tri_one]
  ext l r
  rcases lt_trichotomy l r with h | h | h
  · rw [diagonal_apply_ne _ h.ne, tri_zero a m ha _ l r h]
  · subst l
    rw [diagonal_apply_eq, tri_diag a m ha]
  · rw [diagonal_apply_ne _ h.ne', ← hs, transpose_apply, tri_zero a m ha _ r l h]

theorem K_mul_B (a m : ℕ) (ha : 0 < a) : K a m * B a m = 1 := by
  have h : R a m * (K a m * (R a m)ᵀ * weights a m) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, jacobi_orthogonal a m ha]
    ext i j
    rw [weights, Matrix.mul_diagonal]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, one_div,
        inv_mul_cancel₀ (show (a : ℚ) + 2 * (i.val : ℚ) ≠ 0 by positivity)]
    · rw [Matrix.diagonal_apply_ne _ hij, zero_mul, Matrix.one_apply_ne hij]
  have hr := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin m))).mp h
  simpa only [B, Matrix.mul_assoc] using hr

theorem B_mul_K (a m : ℕ) (ha : 0 < a) : B a m * K a m = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin m))).mp (K_mul_B a m ha)

theorem jacobi_energy (a m : ℕ) (ha : 0 < a) (u : Fin m → ℚ) :
    K a m * B a m = 1 ∧
    dotProduct u ((B a m).mulVec u) =
      ∑ l : Fin m, ((a : ℚ) + 2 * l.val) * ((R a m).mulVec u l)^2 := by
  refine ⟨K_mul_B a m ha, ?_⟩
  rw [B, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weights, Matrix.mulVec_diagonal]
  ring

theorem B_pos (a m : ℕ) (ha : 0 < a) (v : Fin m → ℚ) (hv : v ≠ 0) :
    0 < dotProduct v ((B a m).mulVec v) := by
  have hne : (R a m).mulVec v ≠ 0 := by
    intro hz
    have hv' : (B a m).mulVec v = 0 := by
      rw [B, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
    have h := congrArg (fun w => (K a m).mulVec w) hv'
    change (K a m).mulVec ((B a m).mulVec v) = (K a m).mulVec 0 at h
    rw [Matrix.mulVec_mulVec, K_mul_B a m ha, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact hv h
  have hex : ∃ i, (R a m).mulVec v i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := hex
  rw [(jacobi_energy a m ha v).2]
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ _, mul_pos (by positivity) (sq_pos_of_ne_zero hi)⟩

def gp (a m : ℕ) (d : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  R a m * (diagonal d * K a m + K a m * diagonal d) * (R a m)ᵀ

private theorem gp_split (a m : ℕ) (d : Fin m → ℚ) :
    gp a m d = tri a m d + (tri a m d)ᵀ := by
  simp only [gp, tri, Matrix.mul_add, Matrix.add_mul, transpose_mul, K_symm,
    diagonal_transpose, transpose_transpose, Matrix.mul_assoc]

theorem gp_jacobi_diag (a m : ℕ) (ha : 0 < a) (d : Fin m → ℚ) (r : Fin m) :
    gp a m d r r = 2 * d r / ((a : ℚ) + 2 * (r.val : ℚ)) := by
  rw [gp_split, Matrix.add_apply, transpose_apply, tri_diag a m ha]
  ring

theorem gp_jacobi_entry (a m : ℕ) (ha : 0 < a) (d : Fin m → ℚ)
    (l r : Fin m) (hr : r < l) :
    gp a m d l r = ∑ i ∈ Finset.Ioc r l,
      R a m l i * (d i - d r) * frac a r.val ((a : ℚ) + (i.val : ℚ)) := by
  have hz : tri a m (fun _ => d r) l r = 0 := by
    have h : tri a m (fun _ => d r) l r = d r * tri a m (fun _ => 1) l r := by
      rw [tri_entry a m ha, tri_entry a m ha, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h, tri_one, jacobi_orthogonal a m ha, diagonal_apply_ne _ hr.ne', mul_zero]
  rw [gp_split, Matrix.add_apply, transpose_apply, tri_zero a m ha _ r l hr, add_zero]
  calc
    _ = tri a m d l r - tri a m (fun _ => d r) l r := by rw [hz, sub_zero]
    _ = ∑ i : Fin m, R a m l i * (d i - d r) * frac a r.val ((a : ℚ) + i.val) := by
      rw [tri_entry a m ha, tri_entry a m ha, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hi
      rw [Finset.mem_Ioc] at hi
      rcases lt_trichotomy i r with h | h | h
      · rw [frac_vanish a r.val i.val h, mul_zero]
      · subst i; simp
      · have hl : l < i := lt_of_not_ge (fun hil => hi ⟨h, hil⟩)
        rw [R_zero a m l i hl, zero_mul, zero_mul]

end URHFive

#print axioms URHFive.jacobi_energy
#print axioms URHFive.gp_jacobi_diag
#print axioms URHFive.gp_jacobi_entry
