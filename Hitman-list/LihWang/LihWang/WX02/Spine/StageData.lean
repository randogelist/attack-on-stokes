import LihWang.WX02.Spine.Balance
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
§43.1. At column j the free labels are Iic j. A subset s selects
the columns contributing the new variable. Grouping by cardinality
gives the univariate polynomial in that variable.
-/

noncomputable section
namespace LihWang.WX02
open Finset

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (y : Fin n → ℝ)

private def stageBase (i : Fin n) : ℝ :=
  ∑ l : Fin n, if l.val < j.val then A i l * y l else 0

private def stagePick (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i l => if l ∈ s then A i j else if l ∈ Iic j then stageBase A j y i else A i l

def stageCoeff (k : ℕ) : ℝ :=
  (∑ s ∈ (Iic j).powersetCard k, (stagePick A j y s).permanent) /
    ((j.val + 1).factorial : ℝ)

private theorem stageBase_step (i : Fin n) :
    (∑ l : Fin n, if l.val < j.val + 1 then A i l * y l else 0) =
      A i j * y j + stageBase A j y i := by
  have h (l : Fin n) : (if l.val < j.val + 1 then A i l * y l else 0) =
      (if l = j then A i j * y j else 0) + (if l.val < j.val then A i l * y l else 0) := by
    by_cases hlj : l = j
    · subst l
      simp
    · have hne : l.val ≠ j.val := fun he => hlj (Fin.ext he)
      rw [if_neg hlj, zero_add]
      by_cases hl : l.val < j.val
      · rw [if_pos (by omega : l.val < j.val + 1), if_pos hl]
      · rw [if_neg (by omega : ¬ l.val < j.val + 1), if_neg hl]
  have hs : (∑ l : Fin n, if l = j then A i j * y j else 0) = A i j * y j := by
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · rw [if_pos rfl]
    · intro l _ hl
      exact if_neg hl
  simp only [h, sum_add_distrib, hs, stageBase]

private theorem stagePick_term (σ : Equiv.Perm (Fin n)) {s : Finset (Fin n)}
    (hs : s ⊆ Iic j) :
    ((∏ l ∈ s, A (σ l) j * y j) * ∏ l ∈ Iic j \ s, stageBase A j y (σ l)) *
        (∏ l ∈ (Iic j)ᶜ, A (σ l) l) =
      (∏ l : Fin n, stagePick A j y s (σ l) l) * y j ^ s.card := by
  let f : Fin n → ℝ := fun l => stagePick A j y s (σ l) l
  have ha : (∏ l ∈ s, f l) = ∏ l ∈ s, A (σ l) j := by
    refine prod_congr rfl ?_
    intro l hl
    simp only [f, stagePick, if_pos hl]
  have hb : (∏ l ∈ Iic j \ s, f l) = ∏ l ∈ Iic j \ s, stageBase A j y (σ l) := by
    refine prod_congr rfl ?_
    intro l hl
    obtain ⟨hl₁, hl₂⟩ := mem_sdiff.mp hl
    simp only [f, stagePick, if_neg hl₂, if_pos hl₁]
  have hc : (∏ l ∈ (Iic j)ᶜ, f l) = ∏ l ∈ (Iic j)ᶜ, A (σ l) l := by
    refine prod_congr rfl ?_
    intro l hl
    have h₁ := mem_compl.mp hl
    have h₂ : l ∉ s := fun h => h₁ (hs h)
    simp only [f, stagePick, if_neg h₂, if_neg h₁]
  change _ = (∏ l, f l) * y j ^ s.card
  rw [← prod_mul_prod_compl (Iic j) f, ← prod_sdiff (f := f) hs, ha, hb, hc,
    prod_mul_distrib, prod_const]
  ring

private theorem stagePick_expansion :
    (extracted A y (j.val + 1)).permanent =
      ∑ s ∈ (Iic j).powerset, (stagePick A j y s).permanent * y j ^ s.card := by
  unfold Matrix.permanent
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro σ _
  calc
    _ = (∏ l ∈ Iic j, (A (σ l) j * y j + stageBase A j y (σ l))) *
        (∏ l ∈ (Iic j)ᶜ, A (σ l) l) := by
      rw [← prod_mul_prod_compl (Iic j) (fun l => extracted A y (j.val + 1) (σ l) l)]
      congr 1
      · refine prod_congr rfl ?_
        intro l hl
        have hle : l.val ≤ j.val := (show l ≤ j from Finset.mem_Iic.mp hl)
        rw [extracted, if_pos (Nat.lt_succ_of_le hle)]
        exact stageBase_step A j y (σ l)
      · refine prod_congr rfl ?_
        intro l hl
        have hne : ¬ l.val ≤ j.val := fun h => mem_compl.mp hl (mem_Iic.mpr h)
        rw [extracted, if_neg (by omega : ¬ l.val < j.val + 1)]
    _ = _ := by
      rw [Finset.prod_add (fun l => A (σ l) j * y j) (fun l => stageBase A j y (σ l)),
        Finset.sum_mul]
      refine sum_congr rfl ?_
      intro s hs
      exact stagePick_term A j y σ (mem_powerset.mp hs)

theorem stageCoeff_eval :
    tiltMass (j.val + 1) (stageCoeff A j y) (y j) =
      (extracted A y (j.val + 1)).permanent / ((j.val + 1).factorial : ℝ) := by
  rw [stagePick_expansion,
    Finset.sum_powerset, Fin.card_Iic]
  unfold tiltMass stageCoeff
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl ?_
  intro k _
  refine sum_congr rfl ?_
  intro s hs
  rw [(mem_powersetCard.mp hs).2]
  ring

theorem stageCoeff_value (hy : ∀ i, 0 < y i) :
    tiltMass (j.val + 1) (stageCoeff A j y) (y j) =
      rawStage A y (j.val + 1) * tiltProduct y (j.val + 1) := by
  rw [rawStage, div_mul_cancel₀ _ (tiltProduct_pos hy _).ne']
  exact stageCoeff_eval A j y

/-- Choosing just k is the previous stage with labels k and j interchanged. -/
private theorem stagePick_singleton (k : Fin n) (hk : k ∈ Iic j) :
    (stagePick A j y {k}).permanent = (extracted A y j.val).permanent := by
  have he : stagePick A j y {k} =
      (extracted A y j.val).submatrix id (Equiv.swap k j) := by
    ext i l
    change stagePick A j y {k} i l = extracted A y j.val i (Equiv.swap k j l)
    simp only [stagePick, mem_singleton]
    by_cases hlk : l = k
    · subst l
      rw [if_pos rfl, Equiv.swap_apply_left, extracted, if_neg (lt_irrefl _)]
    rw [if_neg hlk]
    by_cases hlj : l = j
    · subst l
      have hle : k.val ≤ j.val := (show k ≤ j from Finset.mem_Iic.mp hk)
      have hlt : k.val < j.val := lt_of_le_of_ne hle (fun h => hlk (Fin.ext h.symm))
      rw [if_pos (mem_Iic.mpr (le_refl j)), Equiv.swap_apply_right, extracted, if_pos hlt] <;> rfl
    rw [Equiv.swap_apply_of_ne_of_ne hlk hlj, extracted]
    by_cases hl : l ∈ Iic j
    · have hle : l.val ≤ j.val := (show l ≤ j from Finset.mem_Iic.mp hl)
      have hlt : l.val < j.val := lt_of_le_of_ne hle (fun h => hlj (Fin.ext h))
      rw [if_pos hl, if_pos hlt] <;> rfl
    · have hlt : ¬ l.val < j.val := fun h => hl (mem_Iic.mpr h.le)
      rw [if_neg hl, if_neg hlt]
  rw [he, Matrix.permanent_permute_rows]

theorem stageCoeff_linear (hy : ∀ i, 0 < y i) :
    stageCoeff A j y 1 = rawStage A y j.val * tiltProduct y j.val := by
  have he : (∑ s ∈ (Iic j).powersetCard 1, (stagePick A j y s).permanent) =
      ((j.val + 1 : ℕ) : ℝ) * (extracted A y j.val).permanent := by
    rw [powersetCard_one, Finset.sum_map]
    calc
      _ = ∑ _k ∈ Iic j, (extracted A y j.val).permanent := by
        refine sum_congr rfl ?_
        intro k hk
        exact stagePick_singleton A j y k hk
      _ = _ := by rw [sum_const, nsmul_eq_mul, Fin.card_Iic]
  rw [stageCoeff, he, rawStage, div_mul_cancel₀ _ (tiltProduct_pos hy _).ne',
    Nat.factorial_succ, Nat.cast_mul]
  have h : ((j.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact mul_div_mul_left _ _ h

variable {A}

theorem stageCoeff_pos (hp : Positive A) (hj : 0 < j.val) (hy : ∀ i, 0 < y i)
    (k : ℕ) (hk : k ≤ j.val + 1) : 0 < stageCoeff A j y k := by
  have hb (i : Fin n) : 0 < stageBase A j y i := by
    let l : Fin n := ⟨0, by omega⟩
    unfold stageBase
    have hl : 0 < (if l.val < j.val then A i l * y l else 0) := by
      rw [if_pos (show l.val < j.val from hj)]
      exact mul_pos (hp i l) (hy l)
    refine hl.trans_le (single_le_sum
      (f := fun m : Fin n => if m.val < j.val then A i m * y m else 0) ?_ (mem_univ l))
    intro m _
    split_ifs
    · exact (mul_pos (hp i m) (hy m)).le
    · exact le_rfl
  unfold stageCoeff
  refine div_pos ?_ (Nat.cast_pos.mpr (Nat.factorial_pos _))
  refine sum_pos ?_ (powersetCard_nonempty.mpr (by rw [Fin.card_Iic]; exact hk))
  intro s _
  unfold Matrix.permanent
  refine sum_pos ?_ univ_nonempty
  intro σ _
  refine prod_pos ?_
  intro l _
  unfold stagePick
  split_ifs
  · exact hp _ _
  · exact hb _
  · exact hp _ _

def matrixStagePolynomials (hp : Positive A) : StagePolynomials n where
  coeff := stageCoeff A
  positive := fun j y => stageCoeff_pos j y hp
  depends := by
    intro j y z h
    have hb (i : Fin n) : stageBase A j y i = stageBase A j z i := by
      unfold stageBase
      refine sum_congr rfl ?_
      intro l _
      by_cases hl : l.val < j.val
      · simp only [if_pos hl, h l hl]
      · simp only [if_neg hl]
    have he (s : Finset (Fin n)) : stagePick A j y s = stagePick A j z s := by
      ext i l
      simp only [stagePick, hb]
    funext k
    simp only [stageCoeff, he]

/-- A real splitting identity, without assumptions on the signs or
multiplicities of the roots or the sign of the leading constant. -/
def RealStageSplit (r : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ (c : ℝ) (d : ℕ → ℝ), ∀ t : ℝ, tiltMass r a t = c * ∏ i ∈ range r, (d i + t)

theorem RealStageSplit.factors {r : ℕ} {a : ℕ → ℝ} {u : ℝ}
    (hs : RealStageSplit r a) (ha : ∀ k ≤ r, 0 < a k) (hu : 0 < u) :
    ∃ x : ℕ → ℝ, (∀ i ∈ range r, 0 < x i ∧ x i < 1) ∧ BernoulliFactors r a u x := by
  obtain ⟨c, d, he⟩ := hs
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < tiltMass r a t := by
    have h₀ : 0 < a 0 * t ^ 0 := by simpa using ha 0 (Nat.zero_le r)
    unfold tiltMass
    refine h₀.trans_le (single_le_sum (f := fun k => a k * t ^ k) ?_
      (mem_range.mpr (Nat.succ_pos r)))
    intro k hk
    exact mul_nonneg (ha k (Nat.le_of_lt_succ (mem_range.mp hk))).le (pow_nonneg ht k)
  have hd (i : ℕ) (hi : i ∈ range r) : 0 < d i := by
    by_contra h
    have ht := hp (-d i) (neg_nonneg.mpr (le_of_not_gt h))
    have hz : (∏ l ∈ range r, (d l + -d i)) = 0 :=
      Finset.prod_eq_zero (f := fun l => d l + -d i) hi (by simp)
    rw [he, hz, mul_zero] at ht
    exact (lt_irrefl _) ht
  let x := fun i => u / (d i + u)
  refine ⟨x, ?_, ?_⟩
  · intro i hi
    have h := hd i hi
    have h' := add_pos h hu
    exact ⟨div_pos hu h', (div_lt_iff₀ h').mpr (by rw [one_mul]; exact lt_add_of_pos_left _ h)⟩
  · intro z
    calc
      _ = tiltMass r a (u * z) := by
        unfold tiltMass
        simp only [mul_pow, mul_assoc]
      _ = _ := by
        rw [he, he, mul_assoc, ← prod_mul_distrib]
        apply congrArg (fun v : ℝ => c * v)
        refine prod_congr rfl ?_
        intro i hi
        have h := add_pos (hd i hi) hu
        dsimp [x]
        field_simp <;> ring

/-- The factor vectors may be supplied independently at each column. -/
theorem extraction_of_factors (hp : Positive A)
    (hf : ∀ (j : Fin n) (y : Fin n → ℝ), 0 < j.val → (∀ i, 0 < y i) →
      ∃ t : ℕ → ℝ, (∀ i ∈ range (j.val + 1), 0 < t i ∧ t i < 1) ∧
        BernoulliFactors (j.val + 1) (stageCoeff A j y) (y j) t) :
    Nonempty (Extraction A) := by
  apply (matrixStagePolynomials hp).exists_extraction
  intro y hy
  have aux (r : ℕ) : ∃ t : ℕ → ℝ, ∀ j : Fin n, 0 < j.val → r = j.val + 1 →
      (∀ i ∈ range (j.val + 1), 0 < t i ∧ t i < 1) ∧
      BernoulliFactors (j.val + 1) (stageCoeff A j y) (y j) t := by
    by_cases hr : 2 ≤ r ∧ r ≤ n
    · let k : Fin n := ⟨r - 1, by omega⟩
      have hk : k.val = r - 1 := rfl
      obtain ⟨t, ht⟩ := hf k y (by omega) hy
      refine ⟨t, ?_⟩
      intro j hj he
      have h : j = k := Fin.ext (by omega)
      subst j
      exact ht
    · refine ⟨fun _ => 0, ?_⟩
      intro j hj he
      exact (hr ⟨by omega, by omega⟩).elim
  refine ⟨fun r => Classical.choose (aux r), ?_⟩
  exact {
    interior := fun j hj => (Classical.choose_spec (aux (j.val + 1)) j hj rfl).1
    factors := fun j hj => (Classical.choose_spec (aux (j.val + 1)) j hj rfl).2
    value := fun j _ => stageCoeff_value A j y hy
    linear := fun j _ => stageCoeff_linear A j y hy }

/-- Only the real splitting assertion remains for a positive matrix. -/
theorem extraction_of_real_split (hp : Positive A)
    (hs : ∀ (j : Fin n) (y : Fin n → ℝ), 0 < j.val → (∀ i, 0 < y i) →
      RealStageSplit (j.val + 1) (stageCoeff A j y)) :
    Nonempty (Extraction A) := by
  apply extraction_of_factors hp
  intro j y hj hy
  exact (hs j y hj hy).factors (stageCoeff_pos j y hp hj hy) (hy j)


/-- With all columns free the stage splits as a product of the n row factors.
No real-rootedness theorem is needed here. -/
theorem split_top (hp : Positive A) (hj : j.val + 1 = n) :
    RealStageSplit (j.val + 1) (stageCoeff A j y) := by
  let δ : ℕ → ℝ := fun m => if h : m < n then
    stageBase A j y ⟨m,h⟩ / A ⟨m,h⟩ j else 0
  refine ⟨∏ i : Fin n, A i j, δ, ?_⟩
  intro t
  let z := Function.update y j t
  have hz : z j = t := Function.update_self j t y
  have he (l : Fin n) (hl : l.val < j.val) : y l = z l := by
    have hne : l ≠ j := by intro h; subst l; omega
    exact (Function.update_of_ne hne t y).symm
  have hc : stageCoeff A j y = stageCoeff A j z :=
    (matrixStagePolynomials hp).depends j y z he
  have hb (i : Fin n) : stageBase A j z i = stageBase A j y i := by
    unfold stageBase
    refine sum_congr rfl ?_
    intro l _
    split_ifs with h
    · rw [he l h]
    · rfl
  have hr (i : Fin n) :
      (∑ l, A i l * z l) = A i j * (δ i.val + t) := by
    have h := stageBase_step A j z i
    rw [hj] at h
    simp only [Fin.isLt, if_true, hz, hb] at h
    rw [h]
    have hδ : δ i.val = stageBase A j y i / A i j := by simp [δ]
    rw [hδ]
    have hp' := hp i j
    field_simp <;> ring
  have H := stageCoeff_eval A j z
  rw [hz, hj, extracted_top, mul_div_cancel_left₀ _
    (show (n.factorial : ℝ) ≠ 0 from (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne')] at H
  rw [hc, hj, H]
  simp only [hr, prod_mul_distrib]
  apply congrArg (fun w : ℝ => (∏ i : Fin n, A i j) * w)
  refine prod_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_range.mpr i.isLt
  · intro i _ l _ h
    exact Fin.ext h
  · intro m hm
    exact ⟨⟨m,mem_range.mp hm⟩,mem_univ _,rfl⟩
  · intro i _
    rfl

/-- After the explicit top stage, real splitting is needed only in
the intermediate stages with 2 ≤ r < n. -/
theorem extraction_of_interior_split (hp : Positive A)
    (hs : ∀ (l : Fin n) (z : Fin n → ℝ), 0 < l.val → l.val+1 < n →
      (∀ i, 0 < z i) → RealStageSplit (l.val + 1) (stageCoeff A l z)) :
    Nonempty (Extraction A) := by
  apply extraction_of_real_split hp
  intro l z hl hz
  rcases (show l.val + 1 < n ∨ l.val + 1 = n by omega) with h | h
  · exact hs l z hl h hz
  · exact split_top l z hp h

end LihWang.WX02
end
