import Mathlib

/-!
Sharpness of the number of consecutive power sums in the unit-product criterion.

In rank m + 1 take m equally spaced points on the circle of radius 2
and one positive point of modulus 2⁻ᵐ. The m large terms cancel unless
the exponent is divisible by m. Between successive multiples, the sum
therefore has modulus at most one for m − 1 consecutive exponents.
-/

noncomputable section
namespace BlockSharpness

def tuple (m : ℕ) (ζ : ℂ) : Fin (m + 1) → ℂ :=
  Fin.cons ((2 : ℂ) ^ m)⁻¹ (fun i : Fin m => 2 * ζ ^ (i : ℕ))

theorem unit_product {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (∏ i : Fin (m + 1), ‖tuple m ζ i‖) = 1 := by
  rw [Fin.prod_univ_succ]
  simp [tuple, norm_pow, hζ.norm'_eq_one hm.ne']

theorem not_tempered {m : ℕ} (hm : 0 < m) (ζ : ℂ) :
    ¬ ∀ i : Fin (m + 1), ‖tuple m ζ i‖ = 1 := by
  intro h
  have he := h (Fin.succ (⟨0, hm⟩ : Fin m))
  simp only [tuple, Fin.cons_succ] at he
  norm_num at he

theorem vanish {m k : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hk : ¬ m ∣ k) (a : ℂ) :
    ∑ i : Fin m, (a * ζ ^ (i : ℕ)) ^ k = 0 := by
  have hne : ζ ^ k - 1 ≠ 0 :=
    sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd k).mp hk)
  have he : (ζ ^ k) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hs : ∑ i ∈ Finset.range m, (ζ ^ k) ^ i = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hne
    rw [geom_sum_mul, he, sub_self]
  calc
    _ = ∑ i : Fin m, a ^ k * (ζ ^ k) ^ (i : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    _ = 0 := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (ζ ^ k) ^ i), hs, mul_zero]

theorem off_multiples {m k : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hk : ¬ m ∣ k) :
    ‖∑ i : Fin (m + 1), tuple m ζ i ^ k‖ ≤ 1 := by
  rw [Fin.sum_univ_succ]
  simp only [tuple, Fin.cons_zero, Fin.cons_succ, vanish hζ hk, add_zero, norm_pow,
    norm_inv, Complex.norm_ofNat]
  have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp)

/-- Every shorter block length, up to rank minus two, can miss exponential growth. -/
theorem sharpness (m : ℕ) (hm : 2 ≤ m) :
    ∃ α : Fin (m + 1) → ℂ,
      (∏ i, ‖α i‖) = 1 ∧ (¬ ∀ i, ‖α i‖ = 1) ∧
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∀ j : ℕ, j < m - 1 → ‖∑ i, (α i) ^ (k + j)‖ ≤ 1 := by
  have hm' : 0 < m := by omega
  have hζ := Complex.isPrimitiveRoot_exp m hm'.ne'
  refine ⟨tuple m _, unit_product hm' hζ, not_tempered hm' _, ?_⟩
  intro N
  refine ⟨m * N + 1, ?_, ?_⟩
  · have := Nat.mul_le_mul_right N (show 1 ≤ m by omega)
    omega
  · intro j hj
    apply off_multiples hζ
    rw [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_right m N)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

#print axioms sharpness

/-! With reciprocal pairing, take two regular m-gons of radii 2 and 1/2.
A single fixed parameter fills odd rank. -/

private abbrev Index (m r : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin r

private def pairs (m r : ℕ) (ζ : ℂ) : Index m r → ℂ :=
  Sum.elim (Sum.elim (fun i : Fin m => 2 * ζ ^ (i : ℕ))
                      (fun i : Fin m => (2 : ℂ)⁻¹ * ζ ^ (i : ℕ))) (fun _ => 1)

private def swap (m r : ℕ) : Equiv.Perm (Index m r) :=
  Equiv.sumCongr (Equiv.sumComm (Fin m) (Fin m)) (Equiv.refl (Fin r))

private theorem pairs_reciprocal {m : ℕ} (hm : 0 < m) (r : ℕ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (i : Index m r) :
    ‖pairs m r ζ i‖ * ‖pairs m r ζ (swap m r i)‖ = 1 := by
  rcases i with (i | i) | i <;>
    norm_num [pairs, swap, norm_pow, hζ.norm'_eq_one hm.ne']

private theorem pairs_trace {m k : ℕ} (r : ℕ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (hk : ¬ m ∣ k) :
    ∑ i : Index m r, pairs m r ζ i ^ k = (r : ℂ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [pairs, Sum.elim_inl, Sum.elim_inr, vanish hζ hk]
  simp

/-- At every rank n ≥ 2, a paired tuple of radii need not be tempered
even if all power sums away from multiples of ⌊n/2⌋ have norm at most one. -/
theorem paired_off_multiples (n : ℕ) (hn : 2 ≤ n) :
    ∃ (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)),
      (∀ i, ‖α i‖ * ‖α (σ i)‖ = 1) ∧ (¬ ∀ i, ‖α i‖ = 1) ∧
      ∀ k : ℕ, ¬ n / 2 ∣ k → ‖∑ i, (α i) ^ k‖ ≤ 1 := by
  let m := n / 2
  let r := n % 2
  have hm : 0 < m := by unfold m; omega
  have hr : r ≤ 1 := by unfold r; omega
  have hc : Fintype.card (Index m r) = n := by
    simp only [Index, Fintype.card_sum, Fintype.card_fin]
    unfold m r
    omega
  let e := Fintype.equivFinOfCardEq hc
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  refine ⟨fun i => pairs m r ζ (e.symm i), (e.symm.trans (swap m r)).trans e, ?_, ?_, ?_⟩
  · intro i
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using
      pairs_reciprocal hm r hζ (e.symm i)
  · intro h
    have hu := h (e (Sum.inl (Sum.inl ⟨0, hm⟩)))
    simp only [Equiv.symm_apply_apply, pairs, Sum.elim_inl] at hu
    norm_num at hu
  · intro k hk
    have hs := e.symm.sum_comp (fun i => pairs m r ζ i ^ k)
    rw [hs, pairs_trace r hζ hk]
    simpa using (show (r : ℝ) ≤ 1 by exact_mod_cast hr)

#print axioms paired_off_multiples

/-- If only multiples of m can exceed the cutoff, then every interval of
length d·(2m) with d < m has fewer than 2m exceedances. -/
theorem sparse_count {m : ℕ} (hm : 0 < m) (P : ℕ → Prop) [DecidablePred P]
    (only_mult : ∀ k, P k → m ∣ k) {d : ℕ} (hd : d < m) (M : ℕ) :
    ((Finset.Ico M (M + d * (2 * m))).filter P).card < 2 * m := by
  let I := Finset.Ico (M / m) (M / m + 1 + 2 * d)
  have hc : I.card < 2 * m := by
    simp only [I, Nat.card_Ico]
    omega
  suffices hs : (Finset.Ico M (M + d * (2 * m))).filter P ⊆ I.image (fun i => m * i) from
    lt_of_le_of_lt (Finset.card_le_card hs) (lt_of_le_of_lt Finset.card_image_le hc)
  intro k hk
  obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hk
  obtain ⟨j, rfl⟩ := only_mult k hp
  obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hb
  refine Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
  · have hb'' : M / m ≤ m * j / m := Nat.div_le_div_right hl
    simpa [Nat.mul_div_cancel_left _ hm] using hb''
  · have hb' : M < m * (M / m + 1) := by
      rw [mul_add, mul_one]
      have := Nat.mod_add_div M m
      have := Nat.mod_lt M hm
      omega
    apply (Nat.mul_lt_mul_left hm).mp
    calc
      _ < M + d * (2 * m) := hh
      _ < m * (M / m + 1) + d * (2 * m) := Nat.add_lt_add_right hb' _
      _ = _ := by ring

/-- Under reciprocal pairing, rank n requires at least ⌊n/2⌋ consecutive
tests. Even the sparse test from the Ramanujan reduction fails at every
smaller width. The same tuple works for every such width. -/
theorem paired_sharpness (n : ℕ) (hn : 2 ≤ n) :
    ∃ (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)),
      (∀ i, ‖α i‖ * ‖α (σ i)‖ = 1) ∧ (¬ ∀ i, ‖α i‖ = 1) ∧
      (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∀ j : ℕ, j < n / 2 - 1 → ‖∑ i, (α i) ^ (k + j)‖ ≤ 1) ∧
      ∀ d : ℕ, d < n / 2 → ∀ M : ℕ, ∃ L : ℕ,
        ((Finset.Ico M (M + d * L)).filter (fun k => 1 < ‖∑ i, (α i) ^ k‖)).card < L := by
  obtain ⟨α, σ, hp, ht, h⟩ := paired_off_multiples n hn
  have hm : 0 < n / 2 := by omega
  refine ⟨α, σ, hp, ht, ?_, ?_⟩
  · intro N
    refine ⟨n / 2 * N + 1, ?_, ?_⟩
    · have := Nat.mul_le_mul_right N hm
      omega
    · intro j hj
      apply h
      rw [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_right (n / 2) N)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · intro d hd M
    refine ⟨2 * (n / 2), sparse_count hm _ ?_ hd M⟩
    intro k hk
    by_contra hb
    exact (h k hb).not_gt hk

#print axioms paired_sharpness

/-- Without reciprocal pairing, the same count obstruction applies to
every width strictly below rank minus one. -/
theorem unit_sparse_sharpness (m : ℕ) (hm : 1 ≤ m) :
    ∃ α : Fin (m + 1) → ℂ,
      (∏ i, ‖α i‖) = 1 ∧ (¬ ∀ i, ‖α i‖ = 1) ∧
      ∀ d : ℕ, d < m → ∀ M : ℕ, ∃ L : ℕ,
        ((Finset.Ico M (M + d * L)).filter (fun k => 1 < ‖∑ i, (α i) ^ k‖)).card < L := by
  have hζ := Complex.isPrimitiveRoot_exp m (Nat.ne_of_gt hm)
  refine ⟨tuple m _, unit_product hm hζ, not_tempered hm _, ?_⟩
  intro d hd M
  refine ⟨2 * m, sparse_count hm _ ?_ hd M⟩
  intro k hk
  by_contra hb
  exact (off_multiples hζ hb).not_gt hk

#print axioms unit_sparse_sharpness
end BlockSharpness
end
