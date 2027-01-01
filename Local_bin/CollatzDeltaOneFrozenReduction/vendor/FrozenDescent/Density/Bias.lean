/- Adapted from Level.Descent.Density.Bias by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Variation

/-! Removing a fixed periodic weight by partial summation. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset
variable {F : ℕ → Prop} {p : ℕ} {g : ℕ → ℝ} {μ : ℝ}

noncomputable def tally (F : ℕ → Prop) (n : ℕ) : ℝ := ∑ x ∈ range n, lamp F x
noncomputable def average (F : ℕ → Prop) (n : ℕ) : ℝ := tally F n / n

theorem tally_nonneg (F : ℕ → Prop) (n : ℕ) : 0 ≤ tally F n :=
  sum_nonneg fun _ _ => (lamp_mem ..).1

theorem tally_bound (F : ℕ → Prop) (n : ℕ) : tally F n ≤ n := by
  apply (sum_le_sum (s := range n) (g := fun _ => (1:ℝ))
    (fun i _ => (lamp_mem F i).2)).trans_eq
  simp

theorem tally_mono (F : ℕ → Prop) : Monotone (tally F) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => (lamp_mem F i).1

theorem average_mem (F : ℕ → Prop) (n : ℕ) : 0 ≤ average F n ∧ average F n ≤ 1 :=
  ⟨div_nonneg (tally_nonneg ..) (by positivity), div_le_one_of_le₀ (tally_bound ..) (by positivity)⟩

theorem average_mul (F : ℕ → Prop) (n : ℕ) : average F n * n = tally F n := by
  rcases n.eq_zero_or_pos with e|h
  · simp [e,tally]
  exact div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)

structure PeriodMean (g : ℕ → ℝ) (p : ℕ) (μ : ℝ) : Prop where
  pos : 0 < p
  shift : ∀ x, g (p + x) = g x
  total : ∑ x ∈ range p, g x = μ * p

private theorem periodic_antiderivative (hg : PeriodMean g p μ) :
    ∃ W : ℕ → ℝ, W 0 = 0 ∧ (∀ x, W (x + 1) = W x + (g x - μ)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |W x| ≤ B := by
  let W := fun n => ∑ i ∈ range n, (g i - μ)
  have h : ∀ n, W (p + n) = W n := by
    intro n
    unfold W
    rw [sum_range_add, sum_sub_distrib, hg.total, sum_const, card_range, nsmul_eq_mul,
      mul_comm μ, sub_self, zero_add]
    exact sum_congr rfl fun i _ => by rw [hg.shift]
  have hmul (n a : ℕ) : W (p * a + n) = W n := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, Nat.add_comm (p*a) p, Nat.add_assoc, h, ih]
  refine ⟨W, sum_range_zero _, fun x => sum_range_succ _ x, ∑ x ∈ range p, |W x|,
    sum_nonneg (fun _ _ => abs_nonneg _), fun x => ?_⟩
  have eq : W (x % p) = W x := by
    rw [← hmul (x % p) (x / p), Nat.add_comm, Nat.mod_add_div]
  rw [← eq]
  exact single_le_sum (f := fun y => |W y|) (fun i _ => abs_nonneg _) (mem_range.mpr
    (Nat.mod_lt x hg.pos))

noncomputable def measured (F : ℕ → Prop) (g : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, lamp F i * g i

private theorem abel_identity (F : ℕ → Prop) (g W : ℕ → ℝ) (μ : ℝ)
    (h0 : W 0 = 0) (hw : ∀ x, W (x + 1) = W x + (g x - μ)) (n : ℕ) :
    measured F g n - μ * tally F n = lamp F n * W n +
       ∑ i ∈ range n, (lamp F i - lamp F (i + 1)) * W (i + 1) := by
  induction n with
  | zero => simp [measured,tally,h0]
  | succ n ih =>
    unfold measured tally at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ,hw n]
    linear_combination ih

theorem periodic_error (hf : Stable F) (hg : PeriodMean g p μ) :
    Sublinear (fun n => measured F g n - μ * tally F n) := by
  obtain ⟨W,h0,hw,B,hB,hW⟩ := periodic_antiderivative hg
  have hconst : Sublinear (fun _ => B) :=
    Sublinear.bounded (B := B) (fun _ => (abs_of_nonneg hB).le)
  refine (hconst.add ((changes_sublinear hf).const_mul B)).of_le fun n => ?_
  rw [abel_identity F g W μ h0 hw]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (lamp_mem ..).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (lamp_mem ..).2).trans (hW n)
  · rw [changes,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul, abs_sub_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hW _) (abs_nonneg _)

end CollatzLocal.Descent
end
