import Intermediate.LacunaryCore
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! E06: a strictly positive logarithmic margin forces the envelope product
to vanish, independently of E05 and of all arithmetic certificate edges. -/
namespace IrrationalityOperator.Intermediate

open Filter Topology

theorem E06_lacunary_envelope_product_vanishes
    (b d c e : ℕ) (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      lacunaryU b d c e n * lacunaryV b d n < ε := by
  intro ε hε
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have heR : 0 < (e : ℝ) := by exact_mod_cast he
  have hb1 : 1 < (b : ℝ) := by linarith
  have hd1 : 1 < (d : ℝ) := by linarith
  have hdp : 0 < (d : ℝ) := by linarith
  have hdsub : 0 < (d : ℝ)-1 := by linarith
  have hCpos : 0 < (e : ℝ)+(c : ℝ) := by positivity
  let L : ℝ := Real.log (b : ℝ)
  let C : ℝ := Real.log ((e : ℝ)+(c : ℝ))
  have hL : 0 < L := Real.log_pos hb1
  have hL8 : 0 < L/8 := by positivity
  have hinv : (d : ℝ)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_one hdp).2 hd1
  have hratio : Tendsto (fun n : ℕ => (n : ℝ)/(d : ℝ)^n)
      atTop (𝓝 0) := by
    simpa only [pow_one, inv_pow, div_eq_mul_inv] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 1
        (r := (d : ℝ)⁻¹) (by positivity) hinv)
  have hrate : Tendsto (fun n : ℕ => C * ((n : ℝ)/(d : ℝ)^n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hratio.const_mul C
  have hev : ∀ᶠ n : ℕ in atTop, C * ((n : ℝ)/(d : ℝ)^n) < L/8 :=
    hrate.eventually (gt_mem_nhds hL8)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hpower : Tendsto (fun n : ℕ => (d : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hd1
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hpower
    ((-Real.log (ε/2))/(L/8) + 1)
  refine ⟨max N M, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left N M) hn
  have hnM : M ≤ n := le_trans (le_max_right N M) hn
  have hdPow : 0 < (d : ℝ)^n := pow_pos hdp _
  have hrate' : (n : ℝ)*C < (L/8)*(d : ℝ)^n := by
    apply (div_lt_iff₀ hdPow).mp
    calc
      ((n : ℝ)*C)/(d : ℝ)^n = C*((n : ℝ)/(d : ℝ)^n) := by ring
      _ < L/8 := hN n hnN
  have hbudget : ((d : ℝ)^n-1)/((d : ℝ)-1) ≤ (d : ℝ)^n/2 := by
    apply (div_le_iff₀ hdsub).2
    have hh := mul_nonneg (show 0 ≤ (d : ℝ)^n/2 by positivity)
      (show 0 ≤ (d : ℝ)-3 by linarith)
    nlinarith [hh]
  have hbudgetL := mul_le_mul_of_nonneg_right hbudget hL.le
  have hmargin :
      (n : ℝ)*C + (((d : ℝ)^n-1)/((d : ℝ)-1))*L -
        (3/4 : ℝ)*(d : ℝ)^n*L ≤ -(L/8)*(d : ℝ)^n := by
    nlinarith [hrate', hbudgetL]
  have hcut : -(L/8)*(d : ℝ)^n < Real.log (ε/2) := by
    have hm := mul_le_mul_of_nonneg_left (hM n hnM) hL8.le
    have hcancel : (L/8)*((-Real.log (ε/2))/(L/8)+1) =
        -Real.log (ε/2)+L/8 := by
      field_simp [ne_of_gt hL8] <;> ring
    rw [hcancel] at hm
    linarith
  have hCpow : ((e : ℝ)+(c : ℝ))^n = Real.exp ((n : ℝ)*C) := by
    dsimp [C]
    rw [Real.exp_nat_mul, Real.exp_log hCpos]
  have hproduct : lacunaryU b d c e n * lacunaryV b d n =
      2 * Real.exp ((n : ℝ)*C + (((d : ℝ)^n-1)/((d : ℝ)-1))*L -
        (3/4 : ℝ)*(d : ℝ)^n*L) := by
    unfold lacunaryU lacunaryV
    rw [hCpow]
    change (Real.exp ((n : ℝ)*C) *
      Real.exp ((((d : ℝ)^n-1)/((d : ℝ)-1))*L)) *
        (2 * Real.exp (-(3/4 : ℝ)*(d : ℝ)^n*L)) = _
    have harg :
        (n : ℝ)*C + (((d : ℝ)^n-1)/((d : ℝ)-1))*L -
          (3/4 : ℝ)*(d : ℝ)^n*L =
        ((n : ℝ)*C + (((d : ℝ)^n-1)/((d : ℝ)-1))*L) +
          (-(3/4 : ℝ)*(d : ℝ)^n*L) := by ring
    rw [harg, Real.exp_add, Real.exp_add]
    ring
  rw [hproduct]
  calc
    _ < 2 * Real.exp (Real.log (ε/2)) :=
      mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (lt_of_le_of_lt hmargin hcut)) (by norm_num)
    _ = ε := by
      rw [Real.exp_log (by positivity : 0 < ε/2)]
      ring

end IrrationalityOperator.Intermediate
