import LihWang.Spine.Bridge
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Perm

/-! Ordered rows and columns in the coefficients of the permanent. -/

namespace LihWang
open Finset

noncomputable def ordered {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ∑ x : Fin k ↪ Fin n, ∑ y : Fin k ↪ Fin n, ∏ a : Fin k, X A (x a) (y a)

variable {n k : ℕ}

private theorem image_size (y : Fin k ↪ Fin n) : (univ.image y).card = k := by
  rw [card_image_of_injective _ y.injective, card_univ, Fintype.card_fin]

/-- Every fixed set of k columns has exactly k! orderings. -/
private theorem orderings_card (s : Finset (Fin n)) (hs : k = s.card) :
    (univ.filter (fun y : Fin k ↪ Fin n => univ.image y = s)).card = k.factorial := by
  classical
  let place : (Fin k ≃ ↥s) → (Fin k ↪ Fin n) :=
    fun e => e.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ s))
  have hcard : (univ : Finset (Fin k ≃ ↥s)).card = k.factorial := by
    rw [card_univ, Fintype.card_equiv (Finset.equivFinOfCardEq hs.symm).symm,
      Fintype.card_fin]
  refine Eq.trans (Eq.symm ?_) hcard
  refine Finset.card_bij (fun e _ => place e) ?_ ?_ ?_
  · intro e _
    refine mem_filter.mpr ⟨mem_univ _, eq_of_subset_of_card_le ?_ ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact (e i).property
    · rw [image_size]
      exact hs.ge
  · intro e _ e' _ he
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact congrArg (fun y : Fin k ↪ Fin n => y i) he
  · intro y hy
    have him : univ.image y = s := (mem_filter.mp hy).2
    have hmem (i : Fin k) : y i ∈ s := him ▸ mem_image_of_mem y (mem_univ i)
    let g : Fin k → ↥s := fun i => ⟨y i, hmem i⟩
    have hg : Function.Bijective g := by
      constructor
      · intro i j hij
        exact y.injective (congrArg Subtype.val hij)
      · intro a
        have ha : a.val ∈ univ.image y := by rw [him]; exact a.property
        obtain ⟨i, _, hi⟩ := mem_image.mp ha
        exact ⟨i, Subtype.ext hi⟩
    exact ⟨Equiv.ofBijective g hg, mem_univ _, Function.Embedding.ext (fun _ => rfl)⟩

private theorem sum_orderings (k : ℕ) (F : Finset (Fin n) → ℝ) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset, if k = s.card then F s else 0) *
        (k.factorial : ℝ) =
      ∑ y : Fin k ↪ Fin n, F (univ.image y) := by
  have hmap : ∀ y ∈ (univ : Finset (Fin k ↪ Fin n)),
      univ.image y ∈ (univ : Finset (Fin n)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [sum_mul, ← Finset.sum_fiberwise_of_maps_to'
    (g := fun y : Fin k ↪ Fin n => univ.image y) hmap F]
  refine sum_congr rfl ?_
  intro s _
  by_cases hs : k = s.card
  · rw [if_pos hs, sum_const, orderings_card s hs, nsmul_eq_mul, mul_comm]
  · rw [if_neg hs, zero_mul]
    symm
    refine sum_eq_zero ?_
    intro y hy
    exact (hs ((image_size y).symm.trans (congrArg Finset.card (mem_filter.mp hy).2))).elim

/-- Extend the assignment on the k prescribed positions to a permutation. -/
private theorem move_tuple (y z : Fin k ↪ Fin n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, τ (y i) = z i := by
  classical
  let f : Fin n → Fin n := Function.extend y z id
  have hf (i : Fin k) : f (y i) = z i := y.injective.extend_apply z id i
  have hi : Set.InjOn f (↑(univ.image y) : Set (Fin n)) := by
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    rw [hf, hf] at hab
    exact congrArg y (z.injective hab)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (α := Fin n) (t := (univ : Finset (Fin n))) (s := univ.image y)
    (f := f) rfl (subset_univ _) hi
  refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), fun i => ?_⟩
  exact (hg (y i) (mem_image_of_mem y (mem_univ i))).trans (hf i)

private theorem perm_sum_same (y z : Fin k ↪ Fin n) (F : (Fin k ↪ Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), F (y.trans σ.toEmbedding)) =
      ∑ σ : Equiv.Perm (Fin n), F (z.trans σ.toEmbedding) := by
  obtain ⟨τ, hτ⟩ := move_tuple z y
  refine Fintype.sum_equiv (Equiv.equivCongr τ.symm (Equiv.refl (Fin n))) _ _ ?_
  intro σ
  apply congrArg F
  apply Function.Embedding.ext
  intro i
  change σ (y i) = σ (τ (z i))
  rw [hτ]

/-- Double count over permutations and ordered tuples, avoiding division. -/
private theorem perm_average (y : Fin k ↪ Fin n) (F : (Fin k ↪ Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), F (y.trans σ.toEmbedding)) * (n.descFactorial k : ℝ) =
      ∑ _σ : Equiv.Perm (Fin n), ∑ x : Fin k ↪ Fin n, F x := by
  calc
    _ = ∑ _z : Fin k ↪ Fin n, ∑ σ : Equiv.Perm (Fin n), F (y.trans σ.toEmbedding) := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_embedding_eq,
        Fintype.card_fin, Fintype.card_fin, mul_comm]
    _ = ∑ z : Fin k ↪ Fin n, ∑ σ : Equiv.Perm (Fin n), F (z.trans σ.toEmbedding) :=
      sum_congr rfl (fun z _ => perm_sum_same y z F)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro σ _
      exact Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin k)) σ)
        (fun z => F (z.trans σ.toEmbedding)) F (fun _ => rfl)

private theorem split_term (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    (∏ i ∈ s, (A (σ i) i - J n (σ i) i)) * (∏ i ∈ univ \ s, J n (σ i) i) =
      (∏ _i : Fin n, 1 / (n : ℝ)) * (∏ i ∈ s, X A (σ i) i) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n from hn)).ne'
  have he (i : Fin n) : A (σ i) i - J n (σ i) i = 1 / (n : ℝ) * X A (σ i) i := by
    rw [X_eq_scaled_sub hn, ← mul_assoc, div_mul_cancel₀ _ hn0, one_mul]
  have hp : (∏ i ∈ s, (A (σ i) i - J n (σ i) i)) =
      (∏ _i ∈ s, 1 / (n : ℝ)) * ∏ i ∈ s, X A (σ i) i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => he i)
  rw [hp, ← Finset.prod_sdiff (f := fun _ => 1 / (n : ℝ)) (subset_univ s)]
  unfold J
  ring

private theorem coeff_perm (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) (k : ℕ) :
    coeff A k * (k.factorial : ℝ) =
      (∏ _i : Fin n, 1 / (n : ℝ)) *
        ∑ σ : Equiv.Perm (Fin n), ∑ y : Fin k ↪ Fin n, ∏ a, X A (σ (y a)) (y a) := by
  unfold coeff
  rw [sum_mul, mul_sum]
  refine sum_congr rfl ?_
  intro σ _
  let F (s : Finset (Fin n)) :=
    (∏ i ∈ s, (A (σ i) i - J n (σ i) i)) * (∏ i ∈ univ \ s, J n (σ i) i)
  change (∑ s ∈ (univ : Finset (Fin n)).powerset, if k = s.card then F s else 0) *
    (k.factorial : ℝ) = _
  rw [sum_orderings k F, mul_sum]
  refine sum_congr rfl ?_
  intro y _
  unfold F
  rw [split_term A hn σ (univ.image y), Finset.prod_image y.injective.injOn]

theorem coeff_ordered {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (hk : k ≤ n) :
    coeff A k * ((k.factorial : ℝ) * (n.descFactorial k : ℝ)) =
      (J n).permanent * ordered A k := by
  let T (x y : Fin k ↪ Fin n) := ∏ a : Fin k, X A (x a) (y a)
  have hd : (∑ σ : Equiv.Perm (Fin n), ∑ y : Fin k ↪ Fin n,
      ∏ a, X A (σ (y a)) (y a)) * (n.descFactorial k : ℝ) =
      ∑ _σ : Equiv.Perm (Fin n), ordered A k := by
    rw [sum_comm, sum_mul]
    calc
      _ = ∑ y : Fin k ↪ Fin n, ∑ _σ : Equiv.Perm (Fin n),
          ∑ x : Fin k ↪ Fin n, T x y := by
        refine sum_congr rfl ?_
        intro y _
        exact perm_average y (fun x => T x y)
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro σ _
        unfold ordered T
        rw [sum_comm]
  rw [← mul_assoc, coeff_perm A hn k, mul_assoc, hd, mul_sum]
  change _ = (∑ _σ : Equiv.Perm (Fin n), ∏ _i : Fin n, 1 / (n : ℝ)) * ordered A k
  rw [sum_mul]

end LihWang
