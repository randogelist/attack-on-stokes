import OZDI_asym.DensityOne.Assemble
import OZDI_asym.DensityOne.SmallPrimes

/-!
# A common loss for the prime calculations

The degree, the two finite index sets and the factorial all fit in
exp(s⁵). Even after t+1 steps, each with exponent 8s+1, the total
logarithmic loss is bounded by the shell allowance.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

def primeLoss (s : ℕ) := Real.exp ((s : ℝ) ^ 5)

private theorem prime_degree_succ {t s : ℕ} (ht : ((t + 2) ^ 6) ^ (t + 1) ≤ s) :
    t + 1 ≤ s := by
  have h1 : 1 ≤ t + 2 := by omega
  calc
    t + 1 ≤ (t + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (t + 2) ^ 6 := pow_le_pow_right₀ h1 (by decide : 1 ≤ 6)
    _ = ((t + 2) ^ 6) ^ 1 := (pow_one _).symm
    _ ≤ ((t + 2) ^ 6) ^ (t + 1) :=
      pow_le_pow_right₀ (one_le_pow₀ h1) (by omega)
    _ ≤ s := ht

private theorem prime_allowance {i : ℕ} (hs : 8 ≤ shellSize i) :
    (shellSize i : ℝ) ^ 10 ≤ shellU (2 ^ i) (shellSize i) := by
  have hd : ∀ n : ℕ, n < 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  have h16 : shellSize i ^ 16 ≤ 2 ^ i := (shellSize_pow_le i).trans (hd i).le
  have hp : (0 : ℝ) < shellSize i := Nat.cast_pos.mpr (by omega)
  apply (le_div_iff₀ (pow_pos hp 6)).mpr
  rw [← pow_add, show (10 + 6 : ℕ) = 16 by rfl]
  exact_mod_cast h16

private theorem prime_accumulation {s t : ℕ} (hs : 8 ≤ s) (ht : t + 1 ≤ s) :
    (primeLoss s ^ (8 * s + 1)) ^ (t + 1) ≤ Real.exp ((s : ℝ) ^ 10) := by
  have h8 : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (1 : ℝ) ≤ s := by linarith only [h8]
  have h3 : ((8 * s + 1 : ℕ) : ℝ) ≤ (s : ℝ) ^ 3 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (9 : ℝ) ≤ (s : ℝ) ^ 2 := by
      nlinarith only [h8, sq_nonneg ((s : ℝ) - 8)]
    calc
      _ ≤ 9 * (s : ℝ) := by linarith only [h1]
      _ ≤ (s : ℝ) ^ 2 * s := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = _ := by ring
  unfold primeLoss
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  apply Real.exp_monotone
  calc
    _ ≤ (s : ℝ) * ((s : ℝ) ^ 3 * (s : ℝ) ^ 5) :=
      mul_le_mul (Nat.cast_le.mpr ht)
        (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity) (Nat.cast_nonneg _)
    _ = (s : ℝ) ^ 9 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide : 9 ≤ 10)

theorem prime_scales : ∀ᶠ i : ℕ in atTop,
    let t := shellDegree i
    let s := shellSize i
    2 ≤ primeLoss s ∧ (s : ℝ) ≤ primeLoss s ∧ (t.factorial : ℝ) ≤ primeLoss s ∧
      ((grid t).card : ℝ) ≤ primeLoss s ∧ 1 + ((monoCols t).card : ℝ) ≤ primeLoss s ∧
      ((t + 2) ^ 6) ^ (t + 1) ≤ s ∧
      (primeLoss s ^ (8 * s + 1)) ^ (t + 1) ≤ Real.exp (shellU (2 ^ i) s) := by
  filter_upwards [shellSize_tendsto.eventually_ge_atTop 8, shellDegree_bound,
    shellDegree_monomials] with i hs hb hm
  let t := shellDegree i
  let s := shellSize i
  have ht : t + 1 ≤ s := prime_degree_succ hb
  have h8 : (8 : ℝ) ≤ s := by exact_mod_cast (show 8 ≤ s from hs)
  have h1 : (1 : ℝ) ≤ s := by linarith only [h8]
  have h25 : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 5 := pow_le_pow_right₀ h1 (by decide)
  have h15 : (s : ℝ) ≤ (s : ℝ) ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 5)
  have hadd : (s : ℝ) ^ 5 + 1 ≤ primeLoss s := Real.add_one_le_exp _
  have hf : (t.factorial : ℝ) ≤ primeLoss s := by
    have htf : (t.factorial : ℝ) ≤ (s : ℝ) ^ s := by
      exact_mod_cast (Nat.factorial_le ((Nat.le_succ t).trans ht)).trans
        (Nat.factorial_le_pow s)
    have he : (s : ℝ) ≤ Real.exp s := by linarith only [Real.add_one_le_exp (s : ℝ)]
    calc
      _ ≤ (Real.exp s) ^ s := htf.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) he s)
      _ = Real.exp ((s : ℝ) ^ 2) := by rw [pow_two, Real.exp_nat_mul]
      _ ≤ _ := Real.exp_monotone h25
  have hg : ((grid t).card : ℝ) ≤ (s : ℝ) ^ 2 := by
    have hgrid : (grid t).card = (t + 1) ^ 2 := by
      rw [grid, Finset.card_product, Finset.card_range, pow_two]
    rw [hgrid, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ht) 2
  have hc : ((monoCols t).card : ℝ) ≤ s :=
    Nat.cast_le.mpr ((card_monoCols t).trans hm)
  have hl : (s : ℝ) ^ 5 ≤ primeLoss s :=
    (le_add_of_nonneg_right zero_le_one).trans hadd
  have hsl := h15.trans hl
  have hcl : 1 + ((monoCols t).card : ℝ) ≤ primeLoss s := by
    rw [add_comm]
    exact (add_le_add (hc.trans h15) le_rfl).trans hadd
  exact ⟨(by norm_num : (2 : ℝ) ≤ 8).trans (h8.trans hsl), hsl, hf,
    hg.trans (h25.trans hl), hcl, hb,
    (prime_accumulation hs ht).trans (Real.exp_monotone (prime_allowance hs))⟩

end Secondgen.Admission.OZDIAsym.DensityOne

end
