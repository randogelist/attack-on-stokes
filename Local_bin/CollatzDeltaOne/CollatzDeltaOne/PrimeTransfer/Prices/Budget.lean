import CollatzDeltaOne.PrimeTransfer.Prices.Residues

/-!
Numerical part of the source budget. The four exceptional terms in
the geometric sum use the larger right endpoint. The lower bound on
the actual source tickets remains an input, in units of the net budget.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def budgetRate : ℝ := 0.002287
def budgetDecay : ℝ := 0.437705 - budgetRate
def budgetRatio : ℝ := 0.74
def onset : ℝ := 1670 / 10^10

theorem budget_factors :
    0.30 < budgetDecay * 0.693 ∧
    budgetRate * 0.693147181 < 0.001586 ∧
    0.435 < budgetDecay ∧
    29 - 0.40966 * 1.58496 * 21 + 0.437705 - 88 * budgetDecay < -22.514 ∧
    0.00487 < 0.40966 * 1.58496 - 1.48 * budgetDecay ∧
    88 * budgetRate = 25157 / 125000 ∧
    (1.48:ℝ) * 59 < 88 := by
  norm_num [budgetRate, budgetDecay]

theorem budget_ratio_power : 1 < budgetRatio^200 * 2^87 := by
  rw [budgetRatio, show (0.74:ℝ) = 37 / 50 by norm_num,
    div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity), one_mul]
  exact_mod_cast (show (50:ℕ)^200 < 37^200 * 2^87 by decide +kernel)

theorem onset_power : 1 < onset^500 * 2^11257 := by
  rw [onset, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity), one_mul]
  exact_mod_cast (show ((10:ℕ)^10)^500 < 1670^500 * 2^11257 by decide +kernel)

/-- Round up after 100 factors, keeping both integer comparisons small. -/
theorem budget_growth : (1.00338:ℝ)^100000 < 2^487 := by
  have ha : (1.00338:ℝ)^100 ≤ 140134161 / 10^8 := by
    rw [show (1.00338:ℝ) = 50169 / 50000 by norm_num, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (50169:ℕ)^100 * 10^8 ≤ 140134161 * 50000^100 by decide +kernel)
  have hb : (140134161 / 10^8 : ℝ)^1000 < 2^487 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast (show (140134161:ℕ)^1000 < 2^487 * (10^8)^1000 by decide +kernel)
  rw [show (100000:ℕ) = 100 * 1000 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) ha 1000).trans_lt hb

/-- Here the intermediate rational rounds down after 125 factors. -/
theorem budget_late : (2:ℝ)^25157 < 1.149699^125000 := by
  have ha : (3741271295215756:ℝ) / 10^8 ≤ 1.149699^125 := by
    rw [show (1.149699:ℝ) = 1149699 / 1000000 by norm_num, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (3741271295215756:ℕ) * 1000000^125 ≤ 1149699^125 * 10^8
      by decide +kernel)
  have hb : (2:ℝ)^25157 < (3741271295215756 / 10^8 : ℝ)^1000 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast (show (2:ℕ)^25157 * (10^8)^1000 < 3741271295215756^1000
      by decide +kernel)
  rw [show (125000:ℕ) = 125 * 1000 by decide, pow_mul]
  exact hb.trans_le (pow_le_pow_left₀ (by positivity) ha 1000)

def correction (j : ℕ) : ℝ :=
  (((j:ℝ)+1) / 1.30 - (j:ℝ)) * budgetRatio^j

def shape : ℝ :=
  budgetRatio / (1 - budgetRatio)^2 + ∑ j ∈ range 4, correction j

private def remaining (j : ℕ) : ℝ :=
  budgetRatio^j * ((j:ℝ) / (1 - budgetRatio) + budgetRatio / (1 - budgetRatio)^2)

private theorem ordinary_shape (n : ℕ) :
    (∑ j ∈ range n, (j:ℝ)*budgetRatio^j) ≤ budgetRatio / (1 - budgetRatio)^2 := by
  have hs (j : ℕ) : (j:ℝ)*budgetRatio^j + remaining (j+1) = remaining j := by
    unfold remaining
    rw [Nat.cast_succ, pow_succ]
    have hn : 1 - budgetRatio ≠ 0 := by norm_num [budgetRatio]
    field_simp <;> ring
  have he : (∑ j ∈ range n, (j:ℝ)*budgetRatio^j) + remaining n = remaining 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_assoc, hs, ih]
  have hr : 0 ≤ remaining n := by
    have hp : 0 < budgetRatio := by norm_num [budgetRatio]
    have hd : 0 < 1 - budgetRatio := by norm_num [budgetRatio]
    unfold remaining
    positivity
  exact ((le_add_of_nonneg_right hr).trans_eq he).trans_eq (by simp [remaining])

private theorem early_endpoint {j : ℕ} (hj : j < 4) :
    (j:ℝ) ≤ ((j:ℝ)+1) / 1.30 := by
  have h : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
  rw [le_div_iff₀ (by norm_num), show (1.30:ℝ) = 13/10 by norm_num]
  linarith only [h]

/-- Every finite truncation of the geometric majorant is below shape. -/
theorem shape_bound (n : ℕ) :
    (∑ j ∈ range n, max (j:ℝ) (((j:ℝ)+1) / 1.30) * budgetRatio^j) ≤ shape := by
  have hp : 0 < budgetRatio := by norm_num [budgetRatio]
  calc
    _ = ∑ j ∈ range n, ((j:ℝ)*budgetRatio^j + if j < 4 then correction j else 0) := by
      refine sum_congr rfl ?_
      intro j _
      by_cases hj : j < 4
      · rw [if_pos hj, max_eq_right (early_endpoint hj), correction]
        ring
      · have ht : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
        have hm : ((j:ℝ)+1) / 1.30 ≤ j := by
          rw [div_le_iff₀ (by norm_num), show (1.30:ℝ) = 13/10 by norm_num]
          linarith only [ht]
        rw [if_neg hj, max_eq_left hm, add_zero]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, shape]
      refine add_le_add (ordinary_shape n) (sum_le_sum_of_subset_of_nonneg ?_ ?_)
      · intro j hj
        exact mem_range.mpr (mem_filter.mp hj).2
      · intro j hj _
        exact mul_nonneg (sub_nonneg.mpr (early_endpoint (mem_range.mp hj))) (pow_nonneg hp.le j)

def debit : ℝ := 0.001586 * shape * onset / (0.00338 * 1.00338^59)

def fee : ℝ := 1.14 * 0.0731081 * (1.149699 / 17 + 8980 / (44 * 2^20))

def sourceGain : ℝ := 1.12845 * (0.0731079 - 0.056468) - fee

def sourceBase : ℝ := sourceGain * 3.1694 * 10.3705 - 20 / 8192

def net : ℝ :=
  0.00090025 * sourceBase - 1.12845 * (2 / 10^7) - 1 / 10^9 -
    (0.0016 / 2^14 / (1 - budgetRatio)^2 + debit)

theorem sourceBase_pos : 0 < sourceBase := by
  norm_num [sourceBase, sourceGain, fee]

theorem budget : 0.66721 * 0.00057507103 ≤ net := by
  norm_num [net, sourceBase, sourceGain, fee, debit, onset, shape, correction,
    budgetRatio, sum_range_succ]

structure Weights (Y : Finset ℕ) where
  ticket : Band → ℕ → ℝ
  pos : ∀ i, ∀ y ∈ Y, 0 ≤ ticket i y
  total : ∀ i, net ≤ 0.66721 * ∑ y ∈ Y, ticket i y
  point : ∀ i, ∀ y ∈ Y, ticket i y ≤ C0 i * sourceMass y
  residue : ∀ i (r : ℕ),
    (∑ y ∈ Y, if y % modulus = r then ticket i y else 0) ≤
      D0 i * 2^753 / (3:ℝ)^8972

def Weights.ridge {Y : Finset ℕ} (w : Weights Y) : Ridge Y where
  ticket := w.ticket
  pos := w.pos
  total := fun i => le_of_mul_le_mul_left (budget.trans (w.total i)) (by norm_num)
  point := w.point
  residue := w.residue

#print axioms budget_growth
#print axioms budget_late
#print axioms onset_power
#print axioms shape_bound
#print axioms budget
#print axioms Weights.ridge

end CollatzDeltaOne.PrimeTransfer.Prices
end
