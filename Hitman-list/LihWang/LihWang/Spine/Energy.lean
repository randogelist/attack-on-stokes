import LihWang.Spine.Labels
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted terminal patterns. Two positions share a column label.
Retain those two entries and one absolute factor for every other column.
The square-energy estimate works even if the two row labels coincide. -/

namespace LihWang

open Finset

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

private theorem energy_box_product (d : α) (I : Finset α) (S : Finset ι)
    (f : ι → α → ℝ) :
    (∑ x ∈ box d I S, ∏ i ∈ S, f i (x i)) = ∏ i ∈ S, ∑ j ∈ I, f i j := by
  let D : ι → Finset α := fun i => if i ∈ S then I else {d}
  let F : ι → α → ℝ := fun i j => if i ∈ S then f i j else 1
  calc
    _ = ∑ x ∈ box d I S, ∏ i, F i (x i) := by
      refine sum_congr rfl fun x _ => ?_
      exact (Fintype.prod_ite_mem S (fun i => f i (x i))).symm
    _ = ∏ i, ∑ j ∈ D i, F i j :=
      (Finset.prod_univ_sum (κ := fun _ : ι => α) D F).symm
    _ = ∏ i, if i ∈ S then (∑ j ∈ I, f i j) else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [D, F, hi]
    _ = _ := Fintype.prod_ite_mem S (fun i => ∑ j ∈ I, f i j)

/-- Sum a distinguished factor exactly and bound each other coordinate
separately. Dropping injectivity is valid for nonnegative factors. -/
private theorem energy_pivot (d : α) (I : Finset α) {S : Finset ι} {i : ι}
    (hi : i ∈ S) (F : α → ℝ) (G : ι → α → ℝ) {B z : ℝ}
    (hf : ∀ j, 0 ≤ F j) (hg : ∀ b j, 0 ≤ G b j)
    (hB : (∑ j ∈ I, F j) ≤ B) (hz : ∀ b, (∑ j ∈ I, G b j) ≤ z) :
    (∑ y ∈ labels d I S, F (y i) * ∏ b ∈ S.erase i, G b (y b)) ≤
      B * z ^ (S.card - 1) := by
  let H : ι → α → ℝ := fun b j => if b = i then F j else G b j
  have ho (b : ι) (hb : b ∈ S.erase i) (j : α) : H b j = G b j := by
    simp only [H, if_neg (mem_erase.mp hb).1]
  calc
    _ ≤ ∑ y ∈ box d I S, F (y i) * ∏ b ∈ S.erase i, G b (y b) :=
      sum_le_sum_of_subset_of_nonneg (labels_subset_box d I S)
        (fun y _ _ => mul_nonneg (hf _) (prod_nonneg fun b _ => hg b _))
    _ = ∑ y ∈ box d I S, ∏ b ∈ S, H b (y b) := by
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_prod_erase S (fun b => H b (y b)) hi]
      have hmain : H i (y i) = F (y i) := by simp [H]
      rw [hmain]
      exact congrArg (fun u : ℝ => F (y i) * u)
        (prod_congr rfl fun b hb => (ho b hb (y b)).symm)
    _ = (∑ j ∈ I, F j) * ∏ b ∈ S.erase i, ∑ j ∈ I, G b j := by
      rw [energy_box_product d I S H, ← mul_prod_erase S (fun b => ∑ j ∈ I, H b j) hi]
      have hmain : (∑ j ∈ I, H i j) = ∑ j ∈ I, F j := by simp [H]
      rw [hmain]
      exact congrArg (fun u : ℝ => (∑ j ∈ I, F j) * u)
        (prod_congr rfl fun b hb => sum_congr rfl fun j _ => ho b hb j)
    _ ≤ B * z ^ (S.card - 1) := by
      refine mul_le_mul hB ?_ (prod_nonneg fun b _ => sum_nonneg fun j _ => hg b j)
        ((sum_nonneg fun j _ => hf j).trans hB)
      calc
        _ ≤ ∏ _b ∈ S.erase i, z :=
          prod_le_prod (fun b _ => sum_nonneg fun j _ => hg b j) (fun b _ => hz b)
        _ = _ := by rw [prod_const, card_erase_of_mem hi]

private theorem energy_retain {S : Finset ι} {q : ι → ι} (hq : Pattern S ∅ q)
    {i a : ι} (hi : i ∈ S) (ha : a ∉ S) (hqa : q a = i)
    (F : ι → ι → ℝ) (hF : ∀ b c, |F b c| ≤ 1) :
    |∏ b, F b (q b)| ≤
      (|F i i| * |F a i|) * ∏ b ∈ S.erase i, |F b b| := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ b ∈ insert a S, |F b (q b)| :=
      prod_le_prod_of_subset_of_le_one (subset_univ _)
        (fun _ _ => abs_nonneg _) (fun b _ _ => hF b _)
    _ = _ := by
      rw [prod_insert ha, ← mul_prod_erase S (fun b => |F b (q b)|) hi,
        hqa, hq.fix i hi]
      have he : (∏ b ∈ S.erase i, |F b (q b)|) = ∏ b ∈ S.erase i, |F b b| := by
        refine prod_congr rfl fun b hb => ?_
        rw [hq.fix b (mem_erase.mp hb).2]
      rw [he]
      ring

private theorem energy_column (d : α) (u : ι → α → ℝ) {z : ℝ}
    (hu : ∀ b j, |u b j| ≤ 1) (hm : ∀ b, (∑ j, |u b j|) ≤ z)
    {S : Finset ι} {q : ι → ι} (hq : Pattern S ∅ q)
    {i a : ι} (hi : i ∈ S) (ha : a ∉ S) (hqa : q a = i) :
    |∑ y ∈ labels d univ S, ∏ b, u b (y (q b))| ≤
      (((∑ j, u i j ^ 2) + (∑ j, u a j ^ 2)) * (1/2)) * z ^ (S.card - 1) := by
  have hpair : (∑ j, |u i j| * |u a j|) ≤
      ((∑ j, u i j ^ 2) + (∑ j, u a j ^ 2)) * (1/2) := by
    rw [← sum_add_distrib, sum_mul]
    refine sum_le_sum fun j _ => ?_
    have h := sq_nonneg (|u i j| - |u a j|)
    rw [sub_sq, sq_abs, sq_abs] at h
    linarith only [h]
  calc
    _ ≤ ∑ y ∈ labels d univ S, |∏ b, u b (y (q b))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ labels d univ S, (|u i (y i)| * |u a (y i)|) *
          ∏ b ∈ S.erase i, |u b (y b)| :=
      sum_le_sum fun y _ => energy_retain hq hi ha hqa
        (fun b c => u b (y c)) (fun b c => hu b (y c))
    _ ≤ _ := energy_pivot d univ hi (fun j => |u i j| * |u a j|) (fun b j => |u b j|)
      (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (fun _ _ => abs_nonneg _)
      hpair hm

theorem energy_bound [Nonempty ι] (d : α) (I : Finset α) (U : α → α → ℝ)
    {r z : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z) (hc : (I.card : ℝ) ≤ r)
    (hu : ∀ i j, |U i j| ≤ 1) (hm : ∀ i, (∑ j, |U i j|) ≤ z)
    {R S : Finset ι} {p q : ι → ι} (hp : Pattern R ∅ p) (hq : Pattern S ∅ q) :
    |∑ x ∈ labels d I R, ∑ y ∈ labels d univ S, ∏ a, U (x (p a)) (y (q a))| ≤
      r ^ R.card * (z ^ S.card * ((∑ i, ∑ j, U i j ^ 2) / (r * z))) := by
  obtain ⟨i, hi⟩ : S.Nonempty := ⟨_, hq.maps (Classical.choice (inferInstance : Nonempty ι))⟩
  obtain ⟨a, hai, hqa⟩ := hq.multi i hi (by simp)
  have ha : a ∉ S := fun ha' => hai ((hq.fix a ha').symm.trans hqa)
  let B : α → ℝ := fun l => ∑ j, U l j ^ 2
  let E : ℝ := ∑ l, B l
  have hB (l : α) : 0 ≤ B l := sum_nonneg fun _ _ => sq_nonneg _
  have hBI : (∑ l ∈ I, B l) ≤ E :=
    sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun l _ _ => hB l)
  have hcount (b : ι) :
      (∑ x ∈ labels d I R, B (x (p b))) ≤ E * r ^ (R.card - 1) := by
    have hc' (_c : ι) : (∑ _l ∈ I, (1 : ℝ)) ≤ r := by simpa using hc
    simpa using energy_pivot d I (hp.maps b) B (fun _ _ => 1) hB
      (fun _ _ => zero_le_one) hBI hc'
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hz' : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hrpow : r ^ (R.card - 1) * r = r ^ R.card := by
    have h : 1 ≤ R.card := card_pos.mpr ⟨_, hp.maps i⟩
    rw [← pow_succ, Nat.sub_add_cancel h]
  have hzpow : z ^ (S.card - 1) * z = z ^ S.card := by
    have h : 1 ≤ S.card := card_pos.mpr ⟨i, hi⟩
    rw [← pow_succ, Nat.sub_add_cancel h]
  calc
    _ ≤ ∑ x ∈ labels d I R, |∑ y ∈ labels d univ S, ∏ b, U (x (p b)) (y (q b))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ labels d I R,
          ((B (x (p i)) + B (x (p a))) * (1/2)) * z ^ (S.card - 1) :=
      sum_le_sum fun x _ => energy_column d (fun b j => U (x (p b)) j)
        (fun b j => hu (x (p b)) j) (fun b => hm (x (p b))) hq hi ha hqa
    _ ≤ ((E * r ^ (R.card - 1) + E * r ^ (R.card - 1)) * (1/2)) *
          z ^ (S.card - 1) := by
      rw [← sum_mul, ← sum_mul, sum_add_distrib]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add (hcount i) (hcount a)) (by norm_num))
        (pow_nonneg hz'.le _)
    _ = (r ^ (R.card - 1) * z ^ (S.card - 1)) * (E / (r*z) * (r*z)) := by
      rw [div_mul_cancel₀ _ (mul_pos hr' hz').ne']
      ring
    _ = _ := by
      change _ = r ^ R.card * (z ^ S.card * (E / (r*z)))
      rw [← hrpow, ← hzpow]
      ring

end LihWang
