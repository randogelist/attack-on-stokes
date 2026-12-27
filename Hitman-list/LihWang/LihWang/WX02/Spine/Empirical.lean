import LihWang.WX02.Spine.SixReplay
import LihWang.WX02.Spine.Frame

/-!
The quadratic and cubic instances of the order lift in §42.2.
All sums over labels below use the full independent-column block.
The single-column marginal is computed by exchanging a coordinate
with a free index. The distinct-row cubic uses two zero-sum identities.
-/

noncomputable section
namespace LihWang.WX02.SixReplay
open Finset

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {R : Fin 6 → Fin n}

private theorem samples_full (n : ℕ) : samples n 3 = univ := by
  classical
  simp [samples]

private theorem reindex_total {α : Type} [Fintype α] (e : Equiv.Perm α) (f : α → ℝ) :
    (∑ x, f (e x)) = ∑ x, f x :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Exchange the sampled column of label zero with a fresh column. -/
private def exchange (p : Labels n × Fin n) : Labels n × Fin n :=
  ((p.1.1, fun i => if i = 0 then p.2 else p.1.2 i), p.1.2 0)

private theorem exchange_twice (p : Labels n × Fin n) :
    exchange (exchange p) = p := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i
    by_cases h : i = 0 <;> simp [exchange, h]
  · simp [exchange]

private theorem column_total (f : Fin n → ℝ) :
    (n : ℝ) * (∑ s : Labels n, f (s.2 0)) =
      (Fintype.card (Labels n) : ℝ) * ∑ j, f j := by
  let e : Equiv.Perm (Labels n × Fin n) :=
    ⟨exchange, exchange, exchange_twice, exchange_twice⟩
  have h := reindex_total e (fun p => f p.2)
  change (∑ p : Labels n × Fin n, f (p.1.2 0)) = (∑ p : Labels n × Fin n, f p.2) at h
  have split_sum (g : Labels n × Fin n → ℝ) :
      (∑ p, g p) = ∑ s, ∑ j, g (s, j) := Fintype.sum_prod_type g
  rw [split_sum (fun p => f (p.1.2 0)), split_sum (fun p => f p.2)] at h
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] using h

/-- Relabel the six row positions by precomposition. -/
private def rowPerm (n : ℕ) (τ : Equiv.Perm (Fin 6)) : Equiv.Perm (Labels n) where
  toFun s := (τ.trans s.1, s.2)
  invFun s := (τ.symm.trans s.1, s.2)
  left_inv s := by
    refine Prod.ext ?_ rfl
    apply Equiv.ext
    intro i
    exact congrArg s.1 (τ.apply_symm_apply i)
  right_inv s := by
    refine Prod.ext ?_ rfl
    apply Equiv.ext
    intro i
    exact congrArg s.1 (τ.symm_apply_apply i)

private def v (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (s : Labels n) (i : Fin 6) : ℝ := X A (R (s.1 i)) (s.2 0)

private theorem row_total (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) (k : ℕ) :
    6 * (∑ s : Labels n, v A R s 0 ^ k) =
      ∑ s : Labels n, ∑ i : Fin 6, X A (R i) (s.2 0) ^ k := by
  calc
    _ = ∑ _i : Fin 6, ∑ s : Labels n, v A R s 0 ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] <;> norm_num
    _ = ∑ i : Fin 6, ∑ s : Labels n, v A R s i ^ k := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have h := reindex_total (rowPerm n (Equiv.swap 0 i)) (fun s => v A R s 0 ^ k)
      change (∑ s : Labels n, v A R s (Equiv.swap 0 i 0) ^ k) = _ at h
      rw [Equiv.swap_apply_left] at h
      exact h.symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro s _
      exact reindex_total s.1 (fun i => X A (R i) (s.2 0) ^ k)

/-- Full independent-column sampling reproduces the mean of the six
selected rows, with the permanent normalization retained. -/
theorem empirical_power (hn : 10 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin 6 → Fin n) (k : ℕ) :
    6 * (n : ℝ) * average A R 3 (fun x => (x 0)^k) =
      d n * ∑ i, ∑ j, X A (R i) j ^ k := by
  letI : Nonempty (Labels n) :=
    ⟨(Equiv.refl _, fun _ => ⟨0, by omega⟩)⟩
  have hp : (Fintype.card (Labels n) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  unfold average
  rw [samples_full, Finset.card_univ]
  change 6 * (n : ℝ) * (d n * (∑ s : Labels n, v A R s 0 ^ k) /
    (Fintype.card (Labels n) : ℝ)) = _
  refine mul_right_cancel₀ hp ?_
  rw [mul_assoc, div_mul_cancel₀ _ hp]
  calc
    _ = d n * ((n : ℝ) * (6 * ∑ s : Labels n, v A R s 0 ^ k)) := by ring
    _ = _ := by
      rw [row_total, column_total (fun j => ∑ i : Fin 6, X A (R i) j ^ k),
        Finset.sum_comm]
      ring

private theorem weighted_column_zero (hA : DS A) (hR : Frame A R)
    (w : Labels n → ℝ) : (∑ i : Fin 6, ∑ s : Labels n, w s * v A R s i) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro s _
  have hz : (∑ i, v A R s i) = 0 :=
    (reindex_total s.1 (fun i => X A (R i) (s.2 0))).trans (hR.col_sum hA (s.2 0))
  rw [← Finset.mul_sum, hz, mul_zero]

private theorem sum_six (f : Fin 6 → ℝ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero] <;> rfl

/-- With a single sampled column, write B_i for the moment with two
copies of row label 0 and C_i for the moment with labels 0 and 1.
Then B₀+5 B₁=0 and 2 B₁+4 C₂=0. -/
private theorem triple_total (hA : DS A) (hR : Frame A R) :
    10 * (∑ s : Labels n, v A R s 0 * v A R s 1 * v A R s 2) =
      ∑ s : Labels n, v A R s 0 ^ 3 := by
  let B (i : Fin 6) := ∑ s : Labels n, v A R s 0 ^ 2 * v A R s i
  let C (i : Fin 6) := ∑ s : Labels n, v A R s 0 * v A R s 1 * v A R s i
  have hB : (∑ i, B i) = 0 := weighted_column_zero hA hR (fun s => v A R s 0 ^ 2)
  have hC : (∑ i, C i) = 0 :=
    weighted_column_zero hA hR (fun s => v A R s 0 * v A R s 1)
  have hb (i : Fin 6) (hi : i ≠ 0) : B i = B 1 := by
    let τ := Equiv.swap (1 : Fin 6) i
    have h0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
    have h1 : τ 1 = i := Equiv.swap_apply_left _ _
    have e := reindex_total (rowPerm n τ) (fun s => v A R s 0 ^ 2 * v A R s 1)
    change (∑ s : Labels n, v A R s (τ 0) ^ 2 * v A R s (τ 1)) = B 1 at e
    rw [h0, h1] at e
    exact e
  have hc (i : Fin 6) (hi : i ≠ 0) (hj : i ≠ 1) : C i = C 2 := by
    let τ := Equiv.swap (2 : Fin 6) i
    have h0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
    have h1 : τ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hj.symm
    have h2 : τ 2 = i := Equiv.swap_apply_left _ _
    have e := reindex_total (rowPerm n τ) (fun s => v A R s 0 * v A R s 1 * v A R s 2)
    change (∑ s : Labels n, v A R s (τ 0) * v A R s (τ 1) * v A R s (τ 2)) = C 2 at e
    rw [h0, h1, h2] at e
    exact e
  have h0 : C 0 = B 1 := by
    unfold C B
    refine Finset.sum_congr rfl ?_
    intro s _
    ring
  have h1 : C 1 = B 1 := by
    have e := reindex_total (rowPerm n (Equiv.swap 0 1)) (fun s => v A R s 0 ^ 2 * v A R s 1)
    change (∑ s : Labels n, v A R s (Equiv.swap 0 1 0) ^ 2 *
      v A R s (Equiv.swap 0 1 1)) = B 1 at e
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at e
    refine Eq.trans ?_ e
    unfold C
    refine Finset.sum_congr rfl ?_
    intro s _
    ring
  have hcube : B 0 = ∑ s : Labels n, v A R s 0 ^ 3 := by
    unfold B
    refine Finset.sum_congr rfl ?_
    intro s _
    ring
  rw [sum_six, hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
    hb 5 (by decide)] at hB
  rw [sum_six, h0, h1, hc 3 (by decide) (by decide), hc 4 (by decide) (by decide),
    hc 5 (by decide) (by decide)] at hC
  rw [← hcube]
  change 10 * C 2 = B 0
  linarith only [hB, hC]

theorem empirical_triple (hA : DS A) (hR : Frame A R) :
    10 * (empirical A R).m3 = average A R 3 (fun x => (x 0)^3) := by
  have he : 10 * (∑ s : Labels n, monomial [0,10,20] (entries A R s)) =
      ∑ s : Labels n, (entries A R s 0)^3 := by
    simp only [monomial, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ← mul_assoc]
    exact triple_total hA hR
  change 10 * average A R 3 (monomial [0,10,20]) = _
  unfold average
  rw [samples_full, ← mul_div_assoc, mul_left_comm 10, he]

theorem lift_two (hn : 10 ≤ n) (hA : DS A) (hR : Frame A R) :
    (empirical A R).lift n 2 = factor n * coeff A 2 := by
  have he := empirical_power hn A R 2
  rw [hR.quadratic hA] at he
  change 6 * (n : ℝ) * (empirical A R).sq = _ at he
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have heq : 3 * (empirical A R).sq = ((n : ℝ) - 1) * coeff A 2 := by
    refine mul_left_cancel₀ hn' ?_
    linarith only [he]
  simp only [Moments.lift, factor, heq]
  ring

theorem lift_three (hn : 10 ≤ n) (hA : DS A) (hR : Frame A R) :
    (empirical A R).lift n 3 = factor n * coeff A 3 := by
  have he := empirical_power hn A R 3
  rw [← empirical_triple hA hR] at he
  have hc := hR.cubic hA
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have heq : 40 * (empirical A R).m3 =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * coeff A 3 := by
    refine mul_left_cancel₀ hn' ?_
    linarith only [he, hc]
  simp only [Moments.lift, factor, heq]
  ring

/-- Only degrees 4, 5 and 6 remain in the grouped cycle identity. -/
theorem cycle_of_high (hn : 10 ≤ n) (hA : DS A) (hR : Frame A R)
    (hh : ∀ k : ℕ, 4 ≤ k → k ≤ 6 →
      (empirical A R).lift n k = factor n * coeff A k) :
    CycleIdentity A (empirical A R) := by
  intro k hk hu
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | he
  · exact lift_two hn hA hR
  · exact lift_three hn hA hR
  · exact hh k he hu

end LihWang.WX02.SixReplay

