import LihWang.WX02.Spine.StageData
import Mathlib.Data.Complex.BigOperators

/-!
Repeated-column stability by row subtraction.  If the current permanent
is nonzero throughout the product of upper half-planes, each nonzero
row derivative divided by that permanent has negative imaginary part.
Consequently replacing one repeated column by a strictly positive real
column keeps the permanent nonzero.
-/

noncomputable section
namespace LihWang.WX02.Stable
open Finset
variable {n : ℕ}

def stack (A : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Fin n))
    (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if j ∈ F then z i else (A i j : ℂ)

private def put (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (v : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i k => if k = j then v i else M i k

private def cofactor (M : Matrix (Fin n) (Fin n) ℂ) (j i : Fin n) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), if σ j = i then
    (∏ k ∈ univ.erase j, M (σ k) k) else 0

private theorem expand (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (v : Fin n → ℂ) :
    (put M j v).permanent = ∑ i, v i * cofactor M j i := by
  unfold Matrix.permanent cofactor
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro σ _
  rw [sum_eq_single_of_mem (σ j) (mem_univ _)]
  · rw [if_pos rfl, ← mul_prod_erase univ (fun k => put M j v (σ k) k) (mem_univ j)]
    change (if j = j then v (σ j) else M (σ j) j) * _ = _
    rw [if_pos rfl]
    apply congrArg (fun w : ℂ => v (σ j) * w)
    refine prod_congr rfl ?_
    intro l hl
    exact if_neg (mem_erase.mp hl).1
  · intro l _ hl
    rw [if_neg (Ne.symm hl), mul_zero]

variable (A : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Fin n)) (z : Fin n → ℂ)

private theorem free_swap (v : Fin n → ℂ) {j k : Fin n} (hj : j ∈ F) (hk : k ∈ F) :
    (put (stack A F z) k v).permanent = (put (stack A F z) j v).permanent := by
  have he : put (stack A F z) k v =
      (put (stack A F z) j v).submatrix id (Equiv.swap k j) := by
    apply Matrix.ext
    intro i l
    change (if l = k then v i else stack A F z i l) =
      (if Equiv.swap k j l = j then v i else stack A F z i (Equiv.swap k j l))
    by_cases h : l = k
    · subst l
      rw [if_pos rfl, Equiv.swap_apply_left, if_pos rfl]
    rw [if_neg h]
    by_cases h' : l = j
    · subst l
      rw [Equiv.swap_apply_right, if_neg (Ne.symm h)]
      simp only [stack, if_pos hj, if_pos hk]
    rw [Equiv.swap_apply_of_ne_of_ne h h', if_neg h']
  rw [he, Matrix.permanent_permute_rows]

private def rowD (i : Fin n) : ℂ := ∑ j ∈ F, cofactor (stack A F z) j i

private theorem row_total (v : Fin n → ℂ) :
    (∑ i, v i * rowD A F z i) = ∑ j ∈ F, (put (stack A F z) j v).permanent := by
  simp only [rowD, mul_sum, expand]
  exact sum_comm

private theorem row_sub (i : Fin n) (t : ℂ) :
    (stack A F (fun a => if a = i then z a - t else z a)).permanent =
      (stack A F z).permanent - t * rowD A F z i := by
  let w (a : Fin n) := if a = i then z a - t else z a
  change (stack A F w).permanent = (stack A F z).permanent - t * rowD A F z i
  unfold Matrix.permanent rowD cofactor
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro σ _
  let a := σ.symm i
  have ha : σ a = i := σ.apply_symm_apply _
  have hx (k : Fin n) (hk : k ≠ a) : σ k ≠ i := fun he => hk (σ.injective (he.trans ha.symm))
  have hb : (∏ k ∈ univ.erase a, stack A F w (σ k) k) =
      ∏ k ∈ univ.erase a, stack A F z (σ k) k := by
    refine prod_congr rfl ?_
    intro k hk
    simp only [stack, w, if_neg (hx k (mem_erase.mp hk).1)]
  rw [← mul_prod_erase univ (fun k => stack A F w (σ k) k) (mem_univ a),
    ← mul_prod_erase univ (fun k => stack A F z (σ k) k) (mem_univ a), hb]
  by_cases hf : a ∈ F
  · rw [sum_eq_single_of_mem a hf]
    · rw [if_pos ha, ha]
      simp [stack, w, hf, sub_mul]
    · intro k _ hk
      exact if_neg (hx k hk)
  · have hz : (∑ j ∈ F, if σ j = i then
        (∏ k ∈ univ.erase j, stack A F z (σ k) k) else 0) = 0 := by
      refine sum_eq_zero ?_
      intro k hk
      exact if_neg (hx k (fun h => hf (h ▸ hk)))
    rw [hz, mul_zero, sub_zero]
    simp only [stack, if_neg hf]

def Upper (z : Fin n → ℂ) : Prop := ∀ i, 0 < (z i).im

def StableAt (A : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Fin n)) : Prop :=
  ∀ z, Upper z → (stack A F z).permanent ≠ 0

private theorem ratio_im (hs : StableAt A F) (hz : Upper z)
    (i : Fin n) (hd : rowD A F z i ≠ 0) :
    (rowD A F z i / (stack A F z).permanent).im < 0 := by
  let v := rowD A F z i / (stack A F z).permanent
  have hp := hs z hz
  have hv : v ≠ 0 := div_ne_zero hd hp
  by_contra h
  have hm : (v⁻¹).im ≤ 0 := by
    rw [Complex.inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_not_gt h))
      (Complex.normSq_pos.mpr hv).le
  have hu : Upper (fun a => if a = i then z a - v⁻¹ else z a) := by
    intro a
    change 0 < (if a = i then z a - v⁻¹ else z a).im
    split_ifs
    · rw [Complex.sub_im]
      exact sub_pos.mpr (hm.trans_lt (hz a))
    · exact hz a
  apply hs _ hu
  rw [row_sub]
  dsimp only [v]
  rw [inv_div, div_mul_cancel₀ _ hd, sub_self]

private theorem some_row (hs : StableAt A F) (hz : Upper z) {j : Fin n} (hj : j ∈ F) :
    ∃ i, rowD A F z i ≠ 0 := by
  have he (k : Fin n) (hk : k ∈ F) : put (stack A F z) k z = stack A F z := by
    apply Matrix.ext
    intro i l
    by_cases h : l = k
    · subst l
      simp [put, stack, hk]
    · exact if_neg h
  have hd := row_total A F z z
  have hh : (∑ k ∈ F, (put (stack A F z) k z).permanent) =
      (F.card : ℂ) * (stack A F z).permanent := by
    calc
      _ = ∑ _k ∈ F, (stack A F z).permanent :=
        sum_congr rfl (fun k hk => congrArg Matrix.permanent (he k hk))
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hc : (F.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (show F.Nonempty from ⟨j,hj⟩)).ne'
  by_contra! h
  apply mul_ne_zero hc (hs z hz)
  rw [← hh, ← hd]
  exact sum_eq_zero (fun i _ => by rw [h i, mul_zero])

private theorem one_more (hp : Positive A) (hs : StableAt A F)
    {j : Fin n} (hj : j ∈ F) : StableAt A (F.erase j) := by
  intro u hu
  let v (i : Fin n) : ℂ := A i j
  have he : stack A (F.erase j) u = put (stack A F u) j v := by
    apply Matrix.ext
    intro i k
    by_cases h : k = j
    · subst k
      simp [put, stack, v]
    · simp [put, stack, mem_erase, h]
  let s := (stack A F u).permanent
  let b (i : Fin n) := rowD A F u i / s
  have hneg (i) (hi : rowD A F u i ≠ 0) : (v i * b i).im < 0 := by
    change ((A i j : ℂ) * b i).im < 0
    rw [Complex.im_ofReal_mul]
    exact mul_neg_of_pos_of_neg (hp i j) (ratio_im A F u hs hu i hi)
  have ht : (∑ i, v i * b i).im < 0 := by
    obtain ⟨i,hi⟩ := some_row A F u hs hu hj
    rw [Complex.im_sum, ← add_sum_erase univ (fun k => (v k * b k).im) (mem_univ i)]
    refine add_neg_of_neg_of_nonpos (hneg i hi) (sum_nonpos ?_)
    intro k _
    by_cases hk : rowD A F u k = 0
    · simp [b, hk]
    · exact (hneg k hk).le
  intro hx
  rw [he] at hx
  have hzero : (∑ i, v i * b i) = 0 := by
    dsimp only [b]
    simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    rw [row_total]
    have hh : (∑ k ∈ F, (put (stack A F u) k v).permanent) = 0 :=
      sum_eq_zero (fun k hk => (free_swap A F u v hj hk).trans hx)
    rw [hh, zero_mul]
  rw [hzero, Complex.zero_im] at ht
  exact lt_irrefl _ ht

private theorem all_free : StableAt A univ := by
  intro u hu
  have h : (stack A univ u).permanent =
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * ∏ i, u i := by
    unfold Matrix.permanent
    have hh (σ : Equiv.Perm (Fin n)) :
        (∏ i, stack A univ u (σ i) i) = ∏ i, u i := by
      simp only [stack, mem_univ, if_true]
      apply Fintype.prod_equiv σ
      intro i
      rfl
    simp only [hh, sum_const, card_univ, nsmul_eq_mul]
  rw [h]
  refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr ?_)
  · have hc : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    exact_mod_cast hc.ne'
  · intro i _ hi
    have h' := hu i
    rw [hi, Complex.zero_im] at h'
    exact lt_irrefl _ h'

theorem stack_stable (hp : Positive A) : StableAt A F := by
  have aux (S : Finset (Fin n)) : StableAt A (univ \ S) := by
    induction S using Finset.induction_on with
    | empty => simpa only [sdiff_empty] using all_free A
    | @insert j S hj ih =>
      have h : univ \ insert j S = (univ \ S).erase j := by
        ext i
        simp [mem_erase, mem_sdiff, not_or]
      rw [h]
      exact one_more A _ hp ih (mem_sdiff.mpr ⟨mem_univ _,hj⟩)
  have hd : (univ : Finset (Fin n)) \ (univ \ F) = F := by
    ext i
    simp [mem_sdiff]
  simpa only [hd] using aux (univ \ F)

end LihWang.WX02.Stable
end
