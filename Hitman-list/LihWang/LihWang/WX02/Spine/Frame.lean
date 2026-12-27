import LihWang.WX02.Spine.Support
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
§42. Pad the active rows to six labels. Outside their image the centered
matrix vanishes, so sums with positive degree in a row are unchanged.
-/

namespace LihWang.WX02
open Finset

def Frame {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) : Prop :=
  Function.Injective R ∧ ∀ i, i ∉ Set.range R → ∀ j, X A i j = 0

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {R : Fin 6 → Fin n}

theorem exists_frame (hn : 6 ≤ n) (hs : RowSupport A 6) :
    ∃ R : Fin 6 → Fin n, Frame A R := by
  obtain ⟨I, hcard, hout⟩ := hs
  have huniv : 6 ≤ (univ : Finset (Fin n)).card := by simpa using hn
  obtain ⟨S, hsub, _, hS⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ I) hcard huniv
  let e : S ≃ Fin 6 := Finset.equivFinOfCardEq hS
  let R : Fin 6 → Fin n := fun i => (e.symm i).val
  refine ⟨R, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro i hi j
    have hnot : i ∉ I := by
      intro hiI
      let a : S := ⟨i, hsub hiI⟩
      apply hi
      exact ⟨e a, congrArg (fun b : S => b.val) (e.symm_apply_apply a)⟩
    exact X_off_rows (by omega) hout hnot j

namespace Frame

theorem six_le (h : Frame A R) : 6 ≤ n := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective R h.1

theorem support (h : Frame A R) : RowSupport A 6 := by
  have hn := h.six_le
  refine ⟨univ.image R, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  intro i hi j
  have hnot : i ∉ Set.range R := by
    rintro ⟨k, rfl⟩
    exact hi (Finset.mem_image_of_mem R (mem_univ k))
  have hz := h.2 i hnot j
  rw [X_eq_scaled_sub (by omega : 1 ≤ n)] at hz
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n by omega)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)

theorem perm (h : Frame A R) (σ : Equiv.Perm (Fin 6)) :
    Frame A (fun i => R (σ i)) := by
  refine ⟨h.1.comp σ.injective, ?_⟩
  intro i hi
  apply h.2 i
  rintro ⟨j, rfl⟩
  exact hi ⟨σ.symm j, congrArg R (σ.apply_symm_apply j)⟩

theorem sum (h : Frame A R) (f : Fin n → ℝ)
    (hf : ∀ i, i ∉ Set.range R → f i = 0) :
    (∑ i, f (R i)) = ∑ i, f i :=
  Fintype.sum_of_injective R h.1 (fun i => f (R i)) f hf (fun _ => rfl)

theorem col_sum (h : Frame A R) (hA : DS A) (j : Fin n) :
    ∑ i, X A (R i) j = 0 :=
  (h.sum (fun i => X A i j) (fun i hi => h.2 i hi j)).trans (X_col_sum hA j)

theorem col_power (h : Frame A R) (j : Fin n) {k : ℕ} (hk : k ≠ 0) :
    (∑ i, X A (R i) j ^ k) = ∑ i, X A i j ^ k := by
  refine h.sum (fun i => X A i j ^ k) ?_
  intro i hi
  rw [h.2 i hi j, zero_pow hk]

theorem power (h : Frame A R) {k : ℕ} (hk : k ≠ 0) :
    (∑ i, ∑ j, X A (R i) j ^ k) = ∑ i, ∑ j, X A i j ^ k := by
  refine h.sum (fun i => ∑ j, X A i j ^ k) ?_
  intro i hi
  refine Finset.sum_eq_zero ?_
  intro j _
  rw [h.2 i hi j, zero_pow hk]

theorem square (h : Frame A R) :
    (∑ i, ∑ j, X A (R i) j ^ 2) = ∑ i, ∑ j, X A i j ^ 2 :=
  h.power (by decide : (2 : ℕ) ≠ 0)

theorem cube (h : Frame A R) :
    (∑ i, ∑ j, X A (R i) j ^ 3) = ∑ i, ∑ j, X A i j ^ 3 :=
  h.power (by decide : (3 : ℕ) ≠ 0)

theorem square_scaled (h : Frame A R) :
    (∑ i, ∑ j, X A (R i) j ^ 2) = (n : ℝ)^2 * variance A := by
  have hn := h.six_le
  exact h.square.trans (scaled_square_sum (by omega) A)

theorem quadratic (h : Frame A R) (hA : DS A) :
    d n * (∑ i, ∑ j, X A (R i) j ^ 2) =
      2 * (n : ℝ) * ((n : ℝ) - 1) * coeff A 2 := by
  have hn := h.six_le
  have hq := cycle_quadratic (by omega) hA
  rw [h.square_scaled, d]
  unfold scale at hq
  have he := congrArg (fun x : ℝ => (n : ℝ) * x) hq
  linarith only [he]

theorem cubic (h : Frame A R) (hA : DS A) :
    2 * d n * (∑ i, ∑ j, X A (R i) j ^ 3) =
      3 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * coeff A 3 := by
  have hn := h.six_le
  rw [h.cube]
  exact (cycle_cubic (by omega) hA).symm

/-- Sum of ordered products at two distinct rows of one centered column. -/
theorem distinct_pair (h : Frame A R) (hA : DS A) (j : Fin n) :
    (∑ i, ∑ k ∈ univ.erase i, X A (R i) j * X A (R k) j) =
      -(∑ i, X A (R i) j ^ 2) := by
  let x : Fin 6 → ℝ := fun i => X A (R i) j
  have hz : ∑ i, x i = 0 := h.col_sum hA j
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hs : ∑ k ∈ univ.erase i, x k = -x i := by
    have he := Finset.sum_erase_add univ x (mem_univ i)
    rw [hz] at he
    linarith only [he]
  change (∑ k ∈ univ.erase i, x i * x k) = -(x i ^ 2)
  rw [← Finset.mul_sum, hs]
  ring

/-- Sum of ordered products at three distinct rows of one centered column. -/
theorem distinct_triple (h : Frame A R) (hA : DS A) (j : Fin n) :
    (∑ i, ∑ k ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase k,
      X A (R i) j * X A (R k) j * X A (R l) j) =
      2 * ∑ i, X A (R i) j ^ 3 := by
  let x : Fin 6 → ℝ := fun i => X A (R i) j
  have hz : ∑ i, x i = 0 := h.col_sum hA j
  have hs (i : Fin 6) : ∑ k ∈ univ.erase i, x k = -x i := by
    have he := Finset.sum_erase_add univ x (mem_univ i)
    rw [hz] at he
    linarith only [he]
  change (∑ i, ∑ k ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase k, x i * x k * x l) =
    2 * ∑ i, x i ^ 3
  calc
    _ = ∑ i, ∑ k ∈ univ.erase i, (-(x i ^ 2) * x k - x i * x k ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro k hk
      have ht : ∑ l ∈ (univ.erase i).erase k, x l = -x i - x k := by
        have he := Finset.sum_erase_add (univ.erase i) x hk
        rw [hs i] at he
        linarith only [he]
      rw [← Finset.mul_sum, ht]
      ring
    _ = ∑ i, (2 * x i ^ 3 - x i * (∑ k, x k ^ 2)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have hsq : ∑ k ∈ univ.erase i, x k ^ 2 = (∑ k, x k ^ 2) - x i ^ 2 := by
        have he := Finset.sum_erase_add univ (fun k => x k ^ 2) (mem_univ i)
        linarith only [he]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs i, hsq]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hz, zero_mul,
        sub_zero]

end Frame
end LihWang.WX02
