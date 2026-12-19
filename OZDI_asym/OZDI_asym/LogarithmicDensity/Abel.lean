import OZDI_asym.NumericalDensity.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite Abel bound for logarithmically weighted prefix averages -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.LogarithmicDensity

/-- Extend the prefix starting at one by its new final summand. -/
theorem sum_prefix_step (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 (n + 1), g i) =
      (∑ i ∈ Finset.Icc 1 n, g i) + g (n + 1) := by
  have he : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [he, Finset.sum_insert hnot]
  exact add_comm _ _

private theorem abel_step {a x : ℝ} (hx : 0 < x) (ha : a ≤ x) :
    a / x / x + (a + 1) / (x + 1) ≤ (a + 1) / x := by
  have hx' : 0 < x + 1 := add_pos hx zero_lt_one
  have hdiv : a / x ≤ (a + 1) / (x + 1) := by
    apply (div_le_div_iff₀ hx hx').mpr
    rw [mul_add, add_mul, mul_one, one_mul]
    exact add_le_add le_rfl ha
  apply (le_div_iff₀ hx).mpr
  rw [add_mul, div_mul_cancel₀ _ hx.ne']
  calc
    _ ≤ (a + 1) / (x + 1) + (a + 1) / (x + 1) * x := add_le_add hdiv le_rfl
    _ = (a + 1) / (x + 1) * (x + 1) := by ring
    _ = _ := div_mul_cancel₀ _ hx'.ne'

/-- The boundary term (A(N) + 1)/(N + 1) absorbs the discrepancy between
the weights 1/n² and 1/(n(n+1)), including at the empty prefix. -/
theorem abel_upper (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ((∑ i ∈ Finset.Icc 1 n, f i) / (n : ℝ)) / n) ≤
      (∑ i ∈ Finset.Icc 1 N, f i / (i : ℝ)) + 2 := by
  let A (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, f i
  have hup (n : ℕ) : A n ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hu i
      _ = _ := by simp
  have hstep (n : ℕ) : A (n + 1) = A n + f (n + 1) := sum_prefix_step f n
  have h (n : ℕ) :
      (∑ i ∈ Finset.Icc 1 n, A i / (i : ℝ) / i) + (A n + 1) / ((n : ℝ) + 1) ≤
        (∑ i ∈ Finset.Icc 1 n, f i / (i : ℝ)) + 1 := by
    induction n with
    | zero =>
      have hzero : Finset.Icc 1 (0 : ℕ) = ∅ := Finset.Icc_eq_empty_of_lt Nat.zero_lt_one
      simp [A, hzero]
    | succ n ih =>
      rw [Nat.succ_eq_add_one n,
        sum_prefix_step (fun i => A i / (i : ℝ) / i) n,
        sum_prefix_step (fun i => f i / (i : ℝ)) n]
      have hn : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hs := abel_step hn (hup (n + 1))
      have he : (A (n + 1) + 1) / ((n + 1 : ℕ) : ℝ) =
          (A n + 1) / ((n : ℝ) + 1) + f (n + 1) / ((n + 1 : ℕ) : ℝ) := by
        rw [hstep, Nat.cast_add, Nat.cast_one, ← add_div]
        ring
      rw [he] at hs
      linarith only [ih, hs]
  have hnonneg : 0 ≤ A N := Finset.sum_nonneg fun i _ => hf i
  have htail : 0 ≤ (A N + 1) / ((N : ℝ) + 1) :=
    div_nonneg (add_nonneg hnonneg zero_le_one) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  change (∑ i ∈ Finset.Icc 1 N, A i / (i : ℝ) / i) ≤ _
  linarith only [h N, htail]

end Secondgen.Admission.OZDIAsym.LogarithmicDensity

end
