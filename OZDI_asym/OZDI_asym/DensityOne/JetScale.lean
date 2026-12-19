import OZDI_asym.DensityOne.JetForm

/-!
# A uniform bound for the weighted jet derivative argument

The same factor controls the increasing exponential, each atom and
the loss from shrinking gaps. Its accumulated cost fits in exp(s⁵/2).
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def jetBudget (s : ℕ) := Real.exp (4 * (s : ℝ) ^ 2)

theorem jet_budget {s : ℕ} (hs : 16 ≤ s) :
    2 + (s : ℝ) ≤ jetBudget s ∧
      (4 : ℝ) ^ s ≤ jetBudget s * (1 / (s : ℝ)) ∧
      jetBudget s ^ ((s + 7) * s) ≤ Real.exp ((s : ℝ) ^ 5 / 2) := by
  have h16 : (16 : ℝ) ≤ s := by exact_mod_cast hs
  have hp : (0 : ℝ) < s := by linarith only [h16]
  have hsq : 8 * ((s : ℝ) + 7) ≤ (s : ℝ) ^ 2 := by
    nlinarith only [h16, sq_nonneg ((s : ℝ) - 16)]
  unfold jetBudget
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hsq, h16, Real.add_one_le_exp (4 * (s : ℝ) ^ 2)]
  · rw [mul_one_div]
    apply (le_div_iff₀ hp).mpr
    have h4 : 4 ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp 4]
    have he : (s : ℝ) ≤ Real.exp s := by linarith only [Real.add_one_le_exp (s : ℝ)]
    refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) h4 s) he hp.le (by positivity)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_monotone (by linarith only [hsq, h16])
  · rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    apply Real.exp_monotone
    calc
      _ = 8 * ((s : ℝ) + 7) * ((s : ℝ) ^ 3 / 2) := by ring
      _ ≤ (s : ℝ) ^ 2 * ((s : ℝ) ^ 3 / 2) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := by ring

theorem jet_atom_bounds {s : ℕ} (hs : 16 ≤ s) (j : Index)
    (h1 : j.1 < s) (h2 : j.2 < s) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) s) :
    (1 ≤ Real.exp (rate j.1 * x) ∧ Real.exp (rate j.1 * x) ≤ jetBudget s) ∧
      |atom j x| ≤ jetBudget s ∧ 1 ≤ jetBudget s * |atom (j.1, 0) x| := by
  have h16 : (16 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by linarith only [h16]
  have hr : rate j.1 ≤ 4 * (s : ℝ) := by
    have hj : (j.1 : ℝ) ≤ s := Nat.cast_le.mpr h1.le
    unfold rate
    linarith only [hj, h16]
  have hp : 0 ≤ rate j.1 * x := mul_nonneg (by unfold rate; positivity) hx.1
  have hu : Real.exp (rate j.1 * x) ≤ jetBudget s := by
    unfold jetBudget
    apply Real.exp_monotone
    exact (mul_le_mul hr hx.2 hx.1 (by positivity)).trans_eq (by ring)
  refine ⟨⟨Real.one_le_exp_iff.mpr hp, hu⟩, ?_, ?_⟩
  · have hdec : Real.exp (-(rate j.1 * x)) ≤ 1 :=
      (Real.exp_monotone (neg_nonpos.mpr hp)).trans_eq Real.exp_zero
    have he : (s : ℝ) ≤ Real.exp s := by linarith only [Real.add_one_le_exp (s : ℝ)]
    unfold atom
    rw [abs_of_nonneg
      (mul_nonneg (pow_nonneg hx.1 j.2) (Real.exp_pos (-(rate j.1 * x))).le)]
    calc
      _ ≤ x ^ j.2 := mul_le_of_le_one_right (pow_nonneg hx.1 _) hdec
      _ ≤ (s : ℝ) ^ j.2 := pow_le_pow_left₀ hx.1 hx.2 _
      _ ≤ (s : ℝ) ^ s := pow_le_pow_right₀ hs1 h2.le
      _ ≤ (Real.exp s) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) he s
      _ = Real.exp ((s : ℝ) ^ 2) := by rw [pow_two, Real.exp_nat_mul]
      _ ≤ jetBudget s := by
        unfold jetBudget
        exact Real.exp_monotone (by linarith only [sq_nonneg (s : ℝ)])
  · change 1 ≤ jetBudget s * |x ^ (0 : ℕ) * Real.exp (-(rate j.1 * x))|
    rw [pow_zero, one_mul, abs_of_pos (Real.exp_pos _)]
    calc
      1 = Real.exp (rate j.1 * x) * Real.exp (-(rate j.1 * x)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le

end Secondgen.Admission.OZDIAsym.DensityOne

end
