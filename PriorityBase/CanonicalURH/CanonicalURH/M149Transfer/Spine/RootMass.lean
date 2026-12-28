import CanonicalURH.M149Transfer.Spine.Roots

/-! BX80. The coefficient mass in the penalty of (175) is bounded
directly from the existing evaluation-based predicate Monic67. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer

variable {L : ℕ}

private theorem root_norm176 {w : ℂ} (h : Root67 w) : ‖w‖ ≤ 17 := by
  have hr : |w.re| ≤ 1 := by
    rcases h.1 with h₀ | h₀ | h₀ <;> rw [h₀] <;> norm_num
  calc
    ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |w.re| + |w.im| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 17 := by linarith [h.2]

/-- Using all truncation lengths lets the X term simply drop its first slot. -/
private theorem product_bound176 (ξ : Fin L → ℂ) (hr : ∀ i, Root67 (ξ i))
    (s : Finset (Fin L)) (n : ℕ) :
    (∑ i : Fin n, ‖(∏ a ∈ s, (Polynomial.X - Polynomial.C (ξ a))).coeff i.val‖)
      ≤ (18 : ℝ) ^ s.card := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ k =>
      rw [Fin.sum_univ_succ]
      simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, sub_mul, pow_succ]
    let R : Polynomial ℂ := ∏ b ∈ s, (Polynomial.X - Polynomial.C (ξ b))
    have hx : (∑ i : Fin n, ‖(Polynomial.X * R).coeff i.val‖) ≤ (18 : ℝ) ^ s.card := by
      cases n with
      | zero =>
        simpa using (show (0 : ℝ) ≤ 18 ^ s.card by positivity)
      | succ k =>
        rw [Fin.sum_univ_succ]
        simpa [R] using ih k
    have hc : (∑ i : Fin n, ‖(Polynomial.C (ξ a) * R).coeff i.val‖)
        ≤ 17 * (18 : ℝ) ^ s.card := by
      simp only [Polynomial.coeff_C_mul, norm_mul, ← Finset.mul_sum]
      exact mul_le_mul (root_norm176 (hr a)) (ih n)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
    calc
      _ ≤ (∑ i : Fin n, ‖(Polynomial.X * R).coeff i.val‖) +
          (∑ i : Fin n, ‖(Polynomial.C (ξ a) * R).coeff i.val‖) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        rw [Polynomial.coeff_sub]
        exact norm_sub_le _ _
      _ ≤ (18 : ℝ) ^ s.card + 17 * 18 ^ s.card := add_le_add hx hc
      _ = _ := by ring

private theorem coeff_sum176 (s : Finset (Fin (L + 1)))
    (f : Fin (L + 1) → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

theorem norm_sum_bound176 {q : Coeff L} (h : Monic67 q) :
    (∑ i, ‖q i‖) ≤ (18 : ℝ) ^ L := by
  obtain ⟨ξ,hr,he⟩ := h
  let f : Fin (L + 1) → Polynomial ℂ := fun i => Polynomial.C (q i) * Polynomial.X ^ i.val
  have hp : (∑ i, f i) = ∏ a, (Polynomial.X - Polynomial.C (ξ a)) := by
    apply Polynomial.funext
    intro z
    change Polynomial.evalRingHom z (∑ i, f i) =
      Polynomial.evalRingHom z (∏ a, (Polynomial.X - Polynomial.C (ξ a)))
    rw [map_sum, map_prod]
    change (∑ i, (f i).eval z) = ∏ a, (Polynomial.X - Polynomial.C (ξ a)).eval z
    simpa [f, peval] using he z
  have hq (i : Fin (L + 1)) :
      (∏ a, (Polynomial.X - Polynomial.C (ξ a))).coeff i.val = q i := by
    rw [← hp, coeff_sum176, Finset.sum_eq_single i]
    · simp [f, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro k _ hki
      have hk : k.val ≠ i.val := fun e => hki (Fin.ext e)
      simp [f, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk, Ne.symm hk, hki, Ne.symm hki]
    · simp
  simpa only [hq, Finset.card_univ, Fintype.card_fin] using
    product_bound176 ξ hr Finset.univ (L + 1)

theorem mass_bound176 {q : Coeff L} (h : Monic67 q) :
    mass q ≤ (18 : ℝ) ^ (2 * L) := by
  rw [Nat.mul_comm 2 L, pow_mul]
  have hs : 0 ≤ ∑ i, ‖q i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc
    mass q ≤ (∑ i, ‖q i‖) ^ 2 := by
      rw [mass, sq, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun k => ‖q k‖)
          (fun k _ => norm_nonneg _) hi) (norm_nonneg _)
    _ ≤ _ := pow_le_pow_left₀ hs (norm_sum_bound176 h) 2

end UniversalRHTransfer
end
