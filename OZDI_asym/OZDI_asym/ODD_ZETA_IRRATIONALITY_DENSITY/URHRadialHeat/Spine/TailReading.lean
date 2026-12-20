import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.TailKernel
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform tail control for the finite heat reading

The cutoff bounds the product j log p directly. Keeping the two factors
together avoids a second loss in the dilation index. Counting all integers
in the containing rectangle is sufficient for exponential decay.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

private theorem reading_sites_card (n : ℕ) :
    ((sites n).card : ℝ) ≤
      ((16 / Real.log 2 + 1) * Real.exp n) * (2 * Real.exp (16 * (n : ℝ))) := by
  let J := ⌊16 * (n : ℝ) / Real.log 2⌋₊ + 1
  let P := ⌊Real.exp (16 * (n : ℝ))⌋₊ + 1
  have hcnt : (sites n).card ≤ J * P := by
    unfold sites
    delta Nat.Primes
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_subtype]
    exact Nat.mul_le_mul_left J
      ((Finset.card_filter_le (Finset.range P) Nat.Prime).trans_eq (Finset.card_range P))
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hn : (n : ℝ) ≤ Real.exp n := by linarith only [Real.add_one_le_exp (n : ℝ)]
  have hj : (J : ℝ) ≤ (16 / Real.log 2 + 1) * Real.exp n := by
    unfold J
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add ?_ (Real.one_le_exp (Nat.cast_nonneg _))
    calc
      _ ≤ 16 * (n : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
      _ = 16 / Real.log 2 * (n : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  have hp : (P : ℝ) ≤ 2 * Real.exp (16 * (n : ℝ)) := by
    unfold P
    rw [Nat.cast_add, Nat.cast_one, two_mul]
    exact add_le_add (Nat.floor_le (Real.exp_pos _).le) (Real.one_le_exp (by positivity))
  refine (Nat.cast_le.mpr hcnt : ((sites n).card : ℝ) ≤ ((J * P : ℕ) : ℝ)).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul hj hp (Nat.cast_nonneg _) (by positivity)

private theorem reading_weight_le {c : Nat.Primes → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hc : ∀ p, |c p| ≤ D) (n j : ℕ) (p : Nat.Primes)
    (hx : (j, p) ∈ sites n) :
    |(j : ℝ) / 2 ^ j * source c p| ≤ D * (16 * (n : ℝ)) := by
  have hp := p.property.log_pos
  have hs : 1 ≤ Real.sqrt (p.val : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast p.property.one_le)
  have hw : |source c p| ≤ D * Real.log (p.val : ℝ) := by
    rw [source, abs_div, abs_mul, abs_of_pos hp, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (mul_nonneg (abs_nonneg _) hp.le) hs).trans
      (mul_le_mul_of_nonneg_right (hc p) hp.le)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) / 2 ^ j)]
  calc
    _ ≤ (j : ℝ) * (D * Real.log (p.val : ℝ)) :=
      mul_le_mul (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
        hw (abs_nonneg _) (Nat.cast_nonneg _)
    _ = D * ((j : ℝ) * Real.log (p.val : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mem_sites n j p).mp hx).2 hD

/-- Explicit decay for the aggregate truncation error, without a prime-counting estimate. -/
theorem sample_error_exp {c : Nat.Primes → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hc : ∀ p, |c p| ≤ D) (n : ℕ) :
    |samples c n - finiteSamples c n| ≤
      (16 / Real.log 2 + 1) * 2 * D * 16 * Real.exp (-10 * (n : ℝ)) := by
  let A : ℝ := 16 / Real.log 2 + 1
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha : 0 ≤ A := by unfold A; positivity
  have hn : (n : ℝ) ≤ Real.exp n := by linarith only [Real.add_one_le_exp (n : ℝ)]
  have hw : D * (16 * (n : ℝ)) * ((n : ℝ) * Real.exp (-29 * (n : ℝ))) ≤
      D * (16 * Real.exp n) * (Real.exp n * Real.exp (-29 * (n : ℝ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by norm_num)) hD)
      (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le) (by positivity) (by positivity)
  calc
    _ ≤ ((sites n).card : ℝ) *
        (D * (16 * (n : ℝ)) * ((n : ℝ) * Real.exp (-29 * (n : ℝ)))) := by
      unfold samples finiteSamples readWith
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (b := ∑ _x ∈ sites n,
        D * (16 * (n : ℝ)) * ((n : ℝ) * Real.exp (-29 * (n : ℝ))))
        (Finset.sum_le_sum ?_) (by rw [Finset.sum_const, nsmul_eq_mul])
      rintro ⟨j, p⟩ hx
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (reading_weight_le hD hc n j p hx)
        (kernel_sub_short_le n (mul_nonneg (Nat.cast_nonneg j) p.property.log_pos.le))
        (abs_nonneg _) (by positivity)
    _ ≤ (A * Real.exp n * (2 * Real.exp (16 * (n : ℝ)))) *
        (D * (16 * Real.exp n) * (Real.exp n * Real.exp (-29 * (n : ℝ)))) :=
      mul_le_mul (reading_sites_card n) hw (by positivity) (by positivity)
    _ = A * 2 * D * 16 *
        (Real.exp n * Real.exp (16 * (n : ℝ)) * Real.exp n *
          Real.exp n * Real.exp (-29 * (n : ℝ))) := by ring
    _ = _ := by
      unfold A
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        show (n : ℝ) + 16 * (n : ℝ) + n + n + -29 * (n : ℝ) = -10 * (n : ℝ) by ring]

theorem sample_error {c : Nat.Primes → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hc : ∀ p, |c p| ≤ D) :
    ∃ C : ℝ, ∀ n : ℕ, |samples c n - finiteSamples c n| ≤ C := by
  refine ⟨(16 / Real.log 2 + 1) * 2 * D * 16, fun n => (sample_error_exp hD hc n).trans ?_⟩
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine mul_le_of_le_one_right (by positivity) ?_
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))

#print axioms sample_error_exp
#print axioms sample_error

end Secondgen.Admission.OddURH.RadialHeat

end
