import FractalCandidates.Spine.Basic

/-!
BX01.  The zero-based scale is the real Dirichlet series beginning at 2.
A weighted square proves strict log convexity. A telescoping estimate at
exponent 5 then suffices for the uniform upper bound.
-/

noncomputable section

open Filter Topology Set

namespace FractalCandidates
namespace ZetaScale

/-- The term with denominator k + 2 in S n. -/
def term (n k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹ ^ (2*n+5)

def ratio (k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹ ^ 2

lemma term_pos (n k : ℕ) : 0 < term n k := by
  unfold term
  positivity

lemma summable_term (n : ℕ) : Summable (term n) := by
  have h : Summable (fun k : ℕ => ((k : ℝ) ^ (2*n+5))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  change Summable (fun k : ℕ => ((k : ℝ) + 2)⁻¹ ^ (2*n+5))
  simpa only [Nat.cast_add, Nat.cast_ofNat, inv_pow] using
    (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ) ^ (2*n+5))⁻¹) 2).2 h

lemma sum_term (n : ℕ) : HasSum (term n) (S n) :=
  (summable_term n).hasSum

/-- The scale agrees with Mathlib's zeta function on the stated odd integers. -/
lemma S_zeta (n : ℕ) :
    (S n : ℂ) = riemannZeta ((2*n+5 : ℕ) : ℂ) - 1 := by
  let f : ℕ → ℂ := fun k => 1 / (k : ℂ) ^ (2*n+5)
  have h : HasSum (fun k : ℕ => f (k+2)) (S n : ℂ) := by
    simpa only [term, f, one_div, inv_pow, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, Nat.cast_add,
      Nat.cast_ofNat] using Complex.hasSum_ofReal.mpr (sum_term n)
  have hf : Summable f := (summable_nat_add_iff (f := f) 2).mp h.summable
  have init : (∑ i ∈ Finset.range 2, f i) = 1 := by
    have hn : 2*n+5 ≠ 0 := by omega
    simp [Finset.sum_range_succ, f, zero_pow hn]
  rw [zeta_nat_eq_tsum_of_gt_one (k := 2*n+5) (by omega)]
  change (S n : ℂ) = (∑' k, f k) - 1
  rw [← hf.sum_add_tsum_nat_add 2, init, h.tsum_eq]
  ring

lemma w_zeta (n : ℕ) :
    (w n : ℂ) = riemannZeta ((2*n+5 : ℕ) : ℂ) - riemannZeta ((2*n+7 : ℕ) : ℂ) := by
  rw [w, Complex.ofReal_sub, S_zeta, S_zeta, show 2*(n+1)+5 = 2*n+7 by omega]
  ring

lemma S_pos (n : ℕ) : 0 < S n :=
  (term_pos n 0).trans_le (le_hasSum (sum_term n) 0 (fun k _ => (term_pos n k).le))

lemma term_step (n k : ℕ) : term (n+1) k = ratio k * term n k := by
  unfold term ratio
  rw [← pow_add, show 2*(n+1)+5 = 2+(2*n+5) by omega]

lemma ratio_bound (k : ℕ) : 4 * ratio k ≤ 1 := by
  unfold ratio
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma ratio_strict {k : ℕ} (hk : k ≠ 0) : 4 * ratio k < 1 := by
  have hp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  unfold ratio
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  nlinarith

lemma lower_raw (n : ℕ) : 4 * S (n+1) < S n := by
  refine hasSum_lt (i := 1) ?_ ?_ ((sum_term (n+1)).mul_left 4) (sum_term n)
  · intro k
    change 4 * term (n+1) k ≤ term n k
    rw [term_step, ← mul_assoc]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (ratio_bound k) (term_pos n k).le
  · change 4 * term (n+1) 1 < term n 1
    rw [term_step, ← mul_assoc]
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right (ratio_strict (k := 1) (by decide)) (term_pos n 1)

/-- The weighted variance is positive already at the first term. -/
lemma log_convex (n : ℕ) : S (n+1) ^ 2 < S n * S (n+2) := by
  have hp := S_pos n
  let f : ℕ → ℝ := fun k =>
    S n ^ 2 * term (n+2) k + S (n+1) ^ 2 * term n k -
      (2 * S n * S (n+1)) * term (n+1) k
  have hf : HasSum f
      (S n ^ 2 * S (n+2) + S (n+1) ^ 2 * S n -
        (2 * S n * S (n+1)) * S (n+1)) :=
    (((sum_term (n+2)).mul_left (S n ^ 2)).add
      ((sum_term n).mul_left (S (n+1) ^ 2))).sub
        ((sum_term (n+1)).mul_left (2 * S n * S (n+1)))
  have factor (k : ℕ) : f k = (S n * ratio k - S (n+1)) ^ 2 * term n k := by
    dsimp only [f]
    rw [show term (n+2) k = ratio k * term (n+1) k from term_step (n+1) k,
      term_step n]
    ring
  have hp0 : 0 < f 0 := by
    rw [factor]
    have h : 0 < S n * ratio 0 - S (n+1) := by
      norm_num [ratio]
      linarith only [lower_raw n]
    exact mul_pos (pow_pos h 2) (term_pos n 0)
  have hl := le_hasSum hf 0 (fun k _ => by
    rw [factor]
    exact mul_nonneg (sq_nonneg _) (term_pos n k).le)
  apply (mul_lt_mul_iff_right₀ hp).mp
  linear_combination hp0.trans_le hl

lemma decreasing : StrictAnti (fun n => w n / S (n+1)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  change w (n+1) / S (n+2) < w n / S (n+1)
  rw [div_lt_div_iff₀ (S_pos (n+2)) (S_pos (n+1))]
  change (S (n+1) - S (n+2)) * S (n+1) < (S n - S (n+1)) * S (n+2)
  linear_combination log_convex n

private def major (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ)+3)^4)

private lemma fifth_bound (k : ℕ) : term 0 (k+2) ≤ major k - major (k+1) := by
  have aux (x : ℝ) (hx : 0 < x) :
      (x+1)⁻¹ ^ 5 ≤ 1 / (4*x^4) - 1 / (4*(x+1)^4) := by
    rw [inv_pow]
    field_simp
    linarith only [show 0 ≤ 10*x^3 + 10*x^2 + 5*x + 1 by positivity]
  have h := aux ((k : ℝ)+3) (by positivity)
  unfold term major
  push_cast
  convert h using 1 <;> ring_nf

private lemma fifth_tail : (∑' k : ℕ, term 0 (k+2)) ≤ 1/324 := by
  apply Real.tsum_le_of_sum_range_le (fun k => (term_pos 0 (k+2)).le)
  intro N
  calc
    _ ≤ ∑ k ∈ Finset.range N, (major k - major (k+1)) :=
      Finset.sum_le_sum (fun k _ => fifth_bound k)
    _ = major 0 - major N := Finset.sum_range_sub' major N
    _ ≤ major 0 := sub_le_self _ (by unfold major; positivity)
    _ = 1/324 := by norm_num [major]

lemma upper_initial : S 0 < 5 * S 1 := by
  have split : (∑ k ∈ Finset.range 2, term 0 k) +
      (∑' k : ℕ, term 0 (k+2)) = S 0 :=
    (summable_term 0).sum_add_tsum_nat_add 2
  have base : term 1 0 ≤ S 1 :=
    le_hasSum (sum_term 1) 0 (fun k _ => (term_pos 1 k).le)
  have init : (∑ k ∈ Finset.range 2, term 0 k) = 1/32 + 1/243 := by
    norm_num [Finset.sum_range_succ, term]
  rw [init] at split
  norm_num [term] at base
  linarith only [base, split, fifth_tail]

lemma upper (n : ℕ) : w n < 4 * S (n+1) := by
  have h0 : w 0 / S (0+1) < 4 := by
    rw [div_lt_iff₀ (S_pos (0+1))]
    unfold w
    linarith only [upper_initial]
  exact (div_lt_iff₀ (S_pos (n+1))).mp
    (lt_of_le_of_lt (decreasing.antitone (Nat.zero_le n)) h0)

lemma normal_term (n k : ℕ) : (4 : ℝ)^n * term n k =
    (4 * ratio k)^n * term 0 k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, term_step, pow_succ (4 * ratio k)]
    calc
      _ = (4 * ratio k) * (4^n * term n k) := by ring
      _ = _ := by rw [ih]; ring

/-- Tannery's theorem with the exponent-5 series as summable majorant. -/
lemma asymp : Tendsto (fun n : ℕ => (4 : ℝ)^n * S n) atTop (𝓝 (1/32 : ℝ)) := by
  let f (n k : ℕ) : ℝ := 4^n * term n k
  let g (k : ℕ) : ℝ := if k = 0 then 1/32 else 0
  have point (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 (g k)) := by
    by_cases hk : k = 0
    · subst k
      have h : ∀ n : ℕ, f n 0 = 1/32 := by
        intro n
        dsimp only [f]
        rw [normal_term, show 4 * ratio 0 = 1 by norm_num [ratio], one_pow, one_mul]
        norm_num [term]
      simp only [h, g, if_pos rfl]
      exact tendsto_const_nhds
    · have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ 4 * ratio k by unfold ratio; positivity) (ratio_strict hk)
      simpa only [f, normal_term, g, if_neg hk, zero_mul] using
        hlim.mul_const (term 0 k)
  have bound : ∀ᶠ n in (atTop : Filter ℕ), ∀ k, ‖f n k‖ ≤ term 0 k := by
    refine Eventually.of_forall fun n k => ?_
    have hp : 0 ≤ 4 * ratio k := by unfold ratio; positivity
    dsimp only [f]
    rw [Real.norm_eq_abs, normal_term, abs_of_nonneg
      (mul_nonneg (pow_nonneg hp _) (term_pos 0 k).le)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) hp (ratio_bound k)) (term_pos 0 k).le
  have h : Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (∑' k, g k)) :=
    tendsto_tsum_of_dominated_convergence (f := f) (g := g)
      (summable_term 0) point bound
  have hf (n : ℕ) : (∑' k, f n k) = 4^n * S n :=
    ((sum_term n).mul_left ((4 : ℝ)^n)).tsum_eq
  have hg : (∑' k, g k) = 1/32 := by
    rw [tsum_eq_single 0 (fun k hk => by simp [g, hk])]
    simp [g]
  simpa only [hf, hg] using h

/-! The two exact comparisons used for the finite unions in BX08. -/

/-- At the first level the three denominators 2, 3, 4 suffice. -/
lemma first_ratio : 3 * S 0 > 13 * S 1 := by
  let d (k : ℕ) : ℝ := 3 * term 0 k - 13 * term 1 k
  have hd : HasSum d (3 * S 0 - 13 * S 1) :=
    ((sum_term 0).mul_left 3).sub ((sum_term 1).mul_left 13)
  have outside : ∀ k, k ∉ Finset.range 3 → 0 ≤ d k := by
    intro k hk
    have hk' : (3 : ℝ) ≤ k := by
      have h : 3 ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
      exact_mod_cast h
    have h : 13 * ratio k ≤ 3 := by
      unfold ratio
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith
    change 0 ≤ 3 * term 0 k - 13 * term (0+1) k
    rw [sub_nonneg, term_step, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (term_pos 0 k).le
  have hp : 0 < ∑ k ∈ Finset.range 3, d k := by
    norm_num [Finset.sum_range_succ, d, term]
  exact sub_pos.mp (hp.trans_le (sum_le_hasSum _ outside hd))

/-- Beyond denominators 2 and 3, compare exponent 7 to exponent 5
with factor 1/16 and reuse the telescoping bound. -/
lemma second_ratio : 3 * S 1 < 13 * S 2 := by
  have tail (n : ℕ) : Summable (fun k => term n (k+2)) :=
    (summable_nat_add_iff (f := term n) 2).2 (summable_term n)
  have h : (∑' k : ℕ, term 1 (k+2)) ≤ (1/16) * ∑' k : ℕ, term 0 (k+2) := by
    refine hasSum_le ?_ (tail 1).hasSum ((tail 0).hasSum.mul_left (1/16))
    intro k
    have hq : ratio (k+2) ≤ 1/16 := by
      unfold ratio
      rw [inv_pow]
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    change term (0+1) (k+2) ≤ (1/16) * term 0 (k+2)
    rw [term_step]
    exact mul_le_mul_of_nonneg_right hq (term_pos 0 (k+2)).le
  have split : (∑ k ∈ Finset.range 2, term 1 k) +
      (∑' k : ℕ, term 1 (k+2)) = S 1 :=
    (summable_term 1).sum_add_tsum_nat_add 2
  have init : (∑ k ∈ Finset.range 2, term 1 k) = 1/128 + 1/2187 := by
    norm_num [Finset.sum_range_succ, term]
  have base : term 2 0 ≤ S 2 :=
    le_hasSum (sum_term 2) 0 (fun k _ => (term_pos 2 k).le)
  rw [init] at split
  norm_num [term] at base
  linarith only [base, split, h, fifth_tail]

end ZetaScale

/-- BX01 in the zero-based normalization of Basic. -/
theorem scale : ScaleSpec where
  pos := ZetaScale.S_pos
  lower := by
    intro n
    unfold w
    linarith only [ZetaScale.lower_raw n]
  upper := ZetaScale.upper
  decreasing := ZetaScale.decreasing
  asymp := ZetaScale.asymp

end FractalCandidates

end
