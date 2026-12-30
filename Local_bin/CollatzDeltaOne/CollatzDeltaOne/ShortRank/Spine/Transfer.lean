import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Spine.Cut

/-! A single node at a short cut suffices if its continuation weights
exceed the stated threshold at arbitrarily large depths. -/
namespace CollatzDeltaOne.ShortRank

open Filter
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem base_bound (l : ℕ) (hl : 16 ≤ l) :
    (99 : ℝ) * (2 * (l : ℝ)) ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have hl' : (16 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    rw [Nat.cast_succ, pow_succ]
    linarith only [hl', ih]

private theorem numerator_bound (q l : ℕ) (hq : 1 ≤ q) (hl : 16 ≤ l) :
    (99 : ℝ) * (2 * (l : ℝ)) ^ q ≤ 2 ^ (q * l) := by
  have h99 : (99 : ℝ) ≤ 99 ^ q := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 99) hq
  calc
    _ ≤ (99 : ℝ) ^ q * (2 * (l : ℝ)) ^ q :=
      mul_le_mul_of_nonneg_right h99 (by positivity)
    _ = (99 * (2 * (l : ℝ))) ^ q := (mul_pow _ _ _).symm
    _ ≤ ((2 : ℝ) ^ l) ^ q :=
      pow_le_pow_left₀ (by positivity) (base_bound l hl) q
    _ = 2 ^ (q * l) := by rw [← pow_mul, Nat.mul_comm l q]

theorem allowance {q l d : ℕ} (hq : 1 ≤ q) (hl : 16 ≤ l) (hd : d ≤ q * l) :
    (99 / 1000 : ℝ) * ((2 * (l : ℝ)) ^ q / 4 ^ (q * l)) ≤
      (1 / 2 ^ d : ℝ) * (1 / 1000) := by
  have hp : (2 : ℝ) ^ d ≤ 2 ^ (q * l) :=
    pow_le_pow_right₀ (by norm_num) hd
  have h : (99 : ℝ) * (2 * (l : ℝ)) ^ q * 2 ^ d ≤ 4 ^ (q * l) := by
    calc
      _ ≤ (2 : ℝ) ^ (q * l) * 2 ^ (q * l) :=
        mul_le_mul (numerator_bound q l hq hl) hp (by positivity) (by positivity)
      _ = 4 ^ (q * l) := by rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
  rw [← mul_div_assoc]
  conv_rhs => rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity : 0 < (4 : ℝ) ^ (q * l))
    (by positivity : 0 < (2 : ℝ) ^ d)).mpr
  calc
    _ = (1 / 1000 : ℝ) * (99 * (2 * (l : ℝ)) ^ q * 2 ^ d) := by ring
    _ ≤ (1 / 1000 : ℝ) * 4 ^ (q * l) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

private theorem length_bound (k : ℕ) (hk : 3 ≤ k) : 16 ≤ (3 : ℕ) ^ k :=
  (show 16 ≤ (3 : ℕ) ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) hk)

theorem kappa_le {d : ℕ} (hd : d ≤ Q * L) :
    kappa ≤ (1 / 2 ^ d : ℝ) * (1 / 1000) :=
  allowance (q := Q) (l := L)
    (pow_pos (by decide : 0 < (2 : ℕ)) 40)
    (length_bound (2 ^ 34) (by decide)) hd

theorem node_contribution {d y t : ℕ} (hy : y ∈ Inverse.layer d)
    (ht : (1 / 1000 : ℝ) ≤ Inverse.atNode t y) :
    (1 / 2 ^ d : ℝ) * (1 / 1000) ≤ Inverse.weight (d + t) := by
  have hf : (1 / 2 ^ d : ℝ) ≤ Inverse.factor d y := by
    unfold Inverse.factor
    exact div_le_div_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) (by positivity)
  have hn (n : ℕ) (_ : n ∈ Inverse.layer d) :
      0 ≤ Inverse.factor d n * Inverse.atNode t n := by
    apply mul_nonneg (Inverse.factor_nonneg d n)
    unfold Inverse.atNode
    exact Finset.sum_nonneg fun x _ => Inverse.factor_nonneg t x
  rw [Inverse.cut]
  exact (mul_le_mul hf ht (by norm_num) (Inverse.factor_nonneg d y)).trans
    (Finset.single_le_sum (f := fun n => Inverse.factor d n * Inverse.atNode t n) hn hy)

theorem transfer {d y : ℕ} (hy : y ∈ Inverse.layer d) (hd : d ≤ Q * L)
    (hc : ∀ N : ℕ, ∃ t ≥ N, (1 / 1000 : ℝ) ≤ Inverse.atNode t y) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  apply of_shell_and_weight shell_mix
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨t, ht, hc'⟩ := hc N
  refine ⟨d + t, ht.trans (Nat.le_add_left _ _), ?_⟩
  exact (sub_le_self kappa he.le).trans ((kappa_le hd).trans (node_contribution hy hc'))

end CollatzDeltaOne.ShortRank
