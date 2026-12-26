import LihWang.Spine.Counting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-! Ordered products in degrees two and three. We cancel the column
labels first and the row labels second, each time using a zero sum. -/

namespace LihWang

variable {n : ℕ}

private theorem pair_labels (f g : Fin n → ℝ) :
    (∑ e : Fin 2 ↪ Fin n, f (e 0) * g (e 1)) =
      ∑ i, ∑ j, if i ≠ j then f i * g j else 0 := by
  calc
    _ = ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2),
          f p.1 * g p.2 := by
      refine Finset.sum_bij (fun (e : Fin 2 ↪ Fin n) _ => (e 0, e 1)) ?_ ?_ ?_ ?_
      · intro e _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)⟩
      · intro e _ d _ he
        apply Function.Embedding.ext
        intro a
        fin_cases a
        · exact congrArg Prod.fst he
        · exact congrArg Prod.snd he
      · rintro ⟨i, j⟩ hp
        have hij : i ≠ j := (Finset.mem_filter.mp hp).2
        let e : Fin 2 ↪ Fin n :=
          ⟨fun a => if a = 0 then i else j, by
            intro a b hab
            fin_cases a <;> fin_cases b
            · rfl
            · exact (hij hab).elim
            · exact (hij hab.symm).elim
            · rfl⟩
        exact ⟨e, Finset.mem_univ _, rfl⟩
      · intro e _
        rfl
    _ = _ := by rw [Finset.sum_filter, Fintype.sum_prod_type]

private theorem triple_labels (f g h : Fin n → ℝ) :
    (∑ e : Fin 3 ↪ Fin n, f (e 0) * g (e 1) * h (e 2)) =
      ∑ i, ∑ j, ∑ k,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i * g j * h k else 0 := by
  calc
    _ = ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n × Fin n =>
              p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2),
          f p.1 * g p.2.1 * h p.2.2 := by
      refine Finset.sum_bij (fun (e : Fin 3 ↪ Fin n) _ => (e 0, e 1, e 2)) ?_ ?_ ?_ ?_
      · intro e _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun he => (by decide : (0 : Fin 3) ≠ 1) (e.injective he),
          fun he => (by decide : (0 : Fin 3) ≠ 2) (e.injective he),
          fun he => (by decide : (1 : Fin 3) ≠ 2) (e.injective he)⟩
      · intro e _ d _ he
        apply Function.Embedding.ext
        intro a
        fin_cases a
        · exact congrArg Prod.fst he
        · exact congrArg Prod.fst (congrArg Prod.snd he)
        · exact congrArg Prod.snd (congrArg Prod.snd he)
      · rintro ⟨i, j, k⟩ hp
        have hd : i ≠ j ∧ i ≠ k ∧ j ≠ k := (Finset.mem_filter.mp hp).2
        let e : Fin 3 ↪ Fin n :=
          ⟨fun a => if a = 0 then i else if a = 1 then j else k, by
            intro a b hab
            fin_cases a <;> fin_cases b
            · rfl
            · exact (hd.1 hab).elim
            · exact (hd.2.1 hab).elim
            · exact (hd.1 hab.symm).elim
            · rfl
            · exact (hd.2.2 hab).elim
            · exact (hd.2.1 hab.symm).elim
            · exact (hd.2.2 hab.symm).elim
            · rfl⟩
        exact ⟨e, Finset.mem_univ _, rfl⟩
      · intro e _
        rfl
    _ = _ := by simp only [Finset.sum_filter, Fintype.sum_prod_type]

private theorem off_diagonal (f g : Fin n → ℝ) :
    (∑ i, ∑ j, if i ≠ j then f i * g j else 0) =
      (∑ i, f i) * (∑ j, g j) - ∑ i, f i * g i := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : Fin n) : (if i ≠ j then f i * g j else 0) =
      f i * g j - (if i = j then f i * g i else 0) := by
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

private theorem pair_zero (f g : Fin n → ℝ) (hg : ∑ i, g i = 0) :
    (∑ e : Fin 2 ↪ Fin n, f (e 0) * g (e 1)) = -(∑ i, f i * g i) := by
  rw [pair_labels, off_diagonal, hg, mul_zero, zero_sub]

private theorem triple_zero (f g h : Fin n → ℝ)
    (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0) (hh : ∑ i, h i = 0) :
    (∑ e : Fin 3 ↪ Fin n, f (e 0) * g (e 1) * h (e 2)) =
      2 * ∑ i, f i * g i * h i := by
  rw [triple_labels]
  calc
    _ = -(∑ i, ∑ j, if i ≠ j then (f i * h i) * g j else 0) -
        (∑ i, ∑ j, if i ≠ j then f i * (g j * h j) else 0) := by
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst j
        simp
      have corr (k : Fin n) :
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i * g j * h k else 0) =
            f i * g j * h k - (if i = k then f i * g j * h i else 0) -
              (if j = k then f i * g j * h j else 0) := by
        by_cases hik : i = k
        · subst k
          have hji : j ≠ i := fun e => hij e.symm
          simp [hji]
        by_cases hjk : j = k
        · subst k
          simp [hij]
        simp [hij, hik, hjk]
      simp_rw [corr]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hh]
      simp [hij] <;> ring
    _ = _ := by
      rw [off_diagonal (fun i => f i * h i) g, off_diagonal f (fun j => g j * h j),
        hg, hf, mul_zero, zero_mul, zero_sub, zero_sub, neg_neg]
      have hleft : (∑ i, f i * h i * g i) = ∑ i, f i * g i * h i :=
        Finset.sum_congr rfl fun _ _ => by ring
      have hright : (∑ i, f i * (g i * h i)) = ∑ i, f i * g i * h i :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hleft, hright]
      ring

theorem ordered_two {A : Matrix (Fin n) (Fin n) ℝ} (hA : DS A) :
    ordered A 2 = ∑ i, ∑ j, X A i j ^ 2 := by
  unfold ordered
  simp only [Fin.prod_univ_two]
  calc
    _ = ∑ x : Fin 2 ↪ Fin n, -(∑ j, X A (x 0) j * X A (x 1) j) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact pair_zero (X A (x 0)) (X A (x 1)) (X_row_sum hA (x 1))
    _ = -(∑ j, -(∑ i, X A i j * X A i j)) := by
      rw [Finset.sum_neg_distrib, Finset.sum_comm]
      refine congrArg (fun z : ℝ => -z) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      exact pair_zero (fun i => X A i j) (fun i => X A i j) (X_col_sum hA j)
    _ = _ := by
      rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]
      simp only [pow_two]

theorem ordered_three {A : Matrix (Fin n) (Fin n) ℝ} (hA : DS A) :
    ordered A 3 = 4 * (∑ i, ∑ j, X A i j ^ 3) := by
  unfold ordered
  simp only [Fin.prod_univ_three]
  calc
    _ = ∑ x : Fin 3 ↪ Fin n, 2 * ∑ j,
          X A (x 0) j * X A (x 1) j * X A (x 2) j := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact triple_zero (X A (x 0)) (X A (x 1)) (X A (x 2))
        (X_row_sum hA (x 0)) (X_row_sum hA (x 1)) (X_row_sum hA (x 2))
    _ = 2 * ∑ j, 2 * ∑ i, X A i j * X A i j * X A i j := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg (fun z : ℝ => 2 * z) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      exact triple_zero (fun i => X A i j) (fun i => X A i j)
        (fun i => X A i j) (X_col_sum hA j) (X_col_sum hA j) (X_col_sum hA j)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have cube (x : ℝ) : x ^ 3 = x * x * x := by ring
      simp only [cube]
      ring

end LihWang
