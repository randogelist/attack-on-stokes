import LihWang.WX02.Spine.FiniteSample
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Equiv.Basic

/-!
§42. Exchange of row and column labels in sampled monomials.
Both sampling laws are invariant under permutations of their labels.
The zero-sum identity removes a row label occurring exactly once.
-/

noncomputable section
namespace LihWang.WX02.SixReplay
open Finset

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {R : Fin 6 → Fin n}

def word (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) (q : ℕ) (e : List ℕ) : ℝ :=
  average A R q (monomial e)

def renameEdge (ρ κ : Equiv.Perm (Fin 6)) (a : ℕ) : ℕ :=
  10 * (ρ (idx (a / 10))).val + (κ (idx (a % 10))).val

theorem word_perm (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (q : ℕ) {e f : List ℕ} (h : e.Perm f) : word A R q e = word A R q f := by
  have he : monomial e = monomial f := by
    funext x
    exact (h.map x).prod_eq
  unfold word
  rw [he]

theorem idx_row (r c : Fin 6) : idx ((10 * r.val + c.val) / 10) = r := by
  apply Fin.ext
  change ((10 * r.val + c.val) / 10) % 6 = r.val
  omega

theorem idx_col (r c : Fin 6) : idx ((10 * r.val + c.val) % 10) = c := by
  apply Fin.ext
  change ((10 * r.val + c.val) % 10) % 6 = c.val
  omega

theorem entries_pair (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (s : Labels n) (r c : Fin 6) :
    entries A R s (10 * r.val + c.val) = X A (R (s.1 r)) (s.2 c) := by
  rw [entries, idx_row, idx_col]

private def turn (ρ κ : Equiv.Perm (Fin 6)) (s : Labels n) : Labels n :=
  (ρ.trans s.1, fun i => s.2 (κ i))

private theorem turn_inverse (ρ κ : Equiv.Perm (Fin 6)) (s : Labels n) :
    turn ρ.symm κ.symm (turn ρ κ s) = s := by
  refine Prod.ext ?_ ?_
  · apply Equiv.ext
    intro i
    exact congrArg s.1 (ρ.apply_symm_apply i)
  · funext i
    exact congrArg s.2 (κ.apply_symm_apply i)

private theorem turn_mem (ρ κ : Equiv.Perm (Fin 6)) {q : ℕ} {s : Labels n}
    (hs : s ∈ samples n q) : turn ρ κ s ∈ samples n q := by
  classical
  unfold samples at hs ⊢
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases (mem_filter.mp hs).2 with h | h
  · exact Or.inl h
  · exact Or.inr (h.comp κ.injective)

theorem word_relabel (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (q : ℕ) (e : List ℕ) (ρ κ : Equiv.Perm (Fin 6)) :
    word A R q (e.map (renameEdge ρ κ)) = word A R q e := by
  unfold word average
  apply congrArg (fun t : ℝ => d n * t / ((samples n q).card : ℝ))
  refine Finset.sum_bij (fun s _ => turn ρ κ s) ?_ ?_ ?_ ?_
  · intro s hs
    exact turn_mem ρ κ hs
  · intro s _ t _ he
    have hh := congrArg (turn ρ.symm κ.symm) he
    rwa [turn_inverse, turn_inverse] at hh
  · intro s hs
    exact ⟨turn ρ.symm κ.symm s, turn_mem ρ.symm κ.symm hs,
      turn_inverse ρ.symm κ.symm s⟩
  · intro s _
    have he : entries A R s ∘ renameEdge ρ κ = entries A R (turn ρ κ s) := by
      funext a
      rw [Function.comp_apply, renameEdge, entries_pair] <;> rfl
    unfold monomial
    rw [List.map_map, he]

/-- A swap outside the occupied rows fixes every valid edge in the tail. -/
theorem word_unused_row (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (q : ℕ) (I : Finset (Fin 6)) (r i c : Fin 6) (e : List ℕ)
    (hr : r ∉ I) (hi : i ∉ I) (hrows : ∀ a ∈ e, idx (a / 10) ∈ I)
    (hvalid : ∀ a ∈ e, a / 10 < 6 ∧ a % 10 < 6) :
    word A R q ((10 * i.val + c.val) :: e) =
      word A R q ((10 * r.val + c.val) :: e) := by
  have he : e.map (renameEdge (Equiv.swap r i) (Equiv.refl _)) = e := by
    refine Eq.trans ?_ (List.map_id e)
    refine List.map_congr_left ?_
    intro a ha
    have har : idx (a / 10) ≠ r := fun h => hr (h ▸ hrows a ha)
    have hai : idx (a / 10) ≠ i := fun h => hi (h ▸ hrows a ha)
    rw [renameEdge, Equiv.swap_apply_of_ne_of_ne har hai, Equiv.refl_apply]
    change 10 * ((a / 10) % 6) + (a % 10) % 6 = a
    obtain ⟨h₁, h₂⟩ := hvalid a ha
    omega
  have h := word_relabel A R q ((10 * r.val + c.val) :: e)
    (Equiv.swap r i) (Equiv.refl _)
  rw [List.map_cons, he, renameEdge, idx_row, idx_col, Equiv.swap_apply_left,
    Equiv.refl_apply] at h
  exact h

/-- Sum over all possible row labels for a single additional edge. -/
theorem word_column_zero (hR : Frame A R) (hA : DS A) (q : ℕ) (c : Fin 6) (e : List ℕ) :
    (∑ i : Fin 6, word A R q ((10 * i.val + c.val) :: e)) = 0 := by
  have hz : (∑ i : Fin 6, ∑ s ∈ samples n q,
      monomial ((10 * i.val + c.val) :: e) (entries A R s)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero ?_
    intro s _
    have hcol : (∑ i : Fin 6, X A (R (s.1 i)) (s.2 c)) = 0 :=
      (hR.perm s.1).col_sum hA (s.2 c)
    simp only [monomial, List.map_cons, List.prod_cons, entries_pair]
    rw [← Finset.sum_mul, hcol, zero_mul]
  simp only [word, average, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hz, mul_zero, zero_mul]

/-- Each row outside I contributes the same word. Rows in I give the
terms in which the first edge shares an existing row label. -/
theorem word_singleton_row (hR : Frame A R) (hA : DS A) (q : ℕ)
    (I : Finset (Fin 6)) (r c : Fin 6) (e : List ℕ)
    (hr : r ∉ I) (hrows : ∀ a ∈ e, idx (a / 10) ∈ I)
    (hvalid : ∀ a ∈ e, a / 10 < 6 ∧ a % 10 < 6) :
    ((6 : ℝ) - I.card) * word A R q ((10 * r.val + c.val) :: e) +
      (∑ i ∈ I, word A R q ((10 * i.val + c.val) :: e)) = 0 := by
  let F (i : Fin 6) := word A R q ((10 * i.val + c.val) :: e)
  have hsub := Finset.subset_univ I
  have hrest : (∑ i ∈ univ \ I, F i) = ((6 : ℝ) - I.card) * F r := by
    calc
      _ = ∑ _i ∈ univ \ I, F r := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact word_unused_row A R q I r i c e hr (mem_sdiff.mp hi).2 hrows hvalid
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hsub,
          Nat.cast_sub (Finset.card_le_card hsub), card_univ, Fintype.card_fin] <;> norm_num
  change ((6 : ℝ) - I.card) * F r + (∑ i ∈ I, F i) = 0
  rw [← hrest, Finset.sum_sdiff hsub]
  exact word_column_zero hR hA q c e

end LihWang.WX02.SixReplay
end
