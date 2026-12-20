import FRONTIER_PRIME.Spine.ThreeForms

/-!
# Complete periods for the three-form remainder

The centered divisibility indicator has sum zero over a complete period.
Extending the trial interval down to zero and removing the small-variable
cutoff changes only a bounded initial segment, even for an empty interval.
-/

noncomputable section
namespace FrontierPrime.TW

private theorem sum_bound (s : Finset ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hf : ∀ t, |f t| ≤ C) :
    |∑ t ∈ s, f t| ≤ (s.card : ℝ) * C := by
  calc
    _ ≤ ∑ t ∈ s, |f t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ s, C := Finset.sum_le_sum fun t _ => hf t
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem periods_bound (l : ℕ) (hl : 0 < l) (f : ℕ → ℝ)
    (hper : ∀ t, f (l + t) = f t)
    (hzero : (∑ t ∈ Finset.range l, f t) = 0)
    (hf : ∀ t, |f t| ≤ 1) (N : ℕ) :
    |∑ t ∈ Finset.range N, f t| ≤ (l : ℝ) := by
  have aux : ∀ k n : ℕ, n ≤ k → |∑ t ∈ Finset.range n, f t| ≤ (l : ℝ) := by
    intro k
    induction k with
    | zero =>
        intro n hn
        have he : n = 0 := by omega
        simp [he]
    | succ k ih =>
        intro n hn
        by_cases h : l ≤ n
        · have he : n = l + (n - l) := by omega
          rw [he, Finset.sum_range_add, hzero, zero_add]
          simp only [hper]
          exact ih (n - l) (by omega)
        · refine (sum_bound (Finset.range n) f 1 hf).trans ?_
          rw [Finset.card_range, mul_one]
          exact_mod_cast (show n ≤ l by omega)
  exact aux N N le_rfl

private theorem initial_segment (f g : ℕ → ℝ) (K N : ℕ)
    (hf : ∀ t, |f t| ≤ 1) (hg : ∀ t, |g t| ≤ 1)
    (heq : ∀ t, K ≤ t → g t = f t) :
    |∑ t ∈ Finset.range N, g t| ≤
      (K : ℝ) * 2 + |∑ t ∈ Finset.range N, f t| := by
  let s := (Finset.range N).filter fun t => t < K
  have hcard : s.card ≤ K := by
    have hsub : s ⊆ Finset.range K := fun _ h =>
      Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hsmall : (∑ t ∈ Finset.range N, (g t - f t)) = ∑ t ∈ s, (g t - f t) := by
    have hsN : s ⊆ Finset.range N := fun _ h => (Finset.mem_filter.mp h).1
    symm
    apply Finset.sum_subset hsN
    intro t ht hs
    have hkt : K ≤ t := le_of_not_gt fun h => hs (Finset.mem_filter.mpr ⟨ht, h⟩)
    exact sub_eq_zero.mpr (heq t hkt)
  have hdiff (t : ℕ) : |g t - f t| ≤ 2 := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith only [hf t, hg t]
  have he : (∑ t ∈ Finset.range N, g t) =
      (∑ t ∈ s, (g t - f t)) + ∑ t ∈ Finset.range N, f t := by
    rw [← hsmall, Finset.sum_sub_distrib, sub_add_cancel]
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (sum_bound s (fun t => g t - f t) 2 hdiff).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)

private def hit (a b l t : ℕ) : ℝ := if l ∣ forms a b t then 1 else 0

private theorem hit_shift (a b l t : ℕ) : hit a b l (l + t) = hit a b l t := by
  have ht : l + t ≡ t [MOD l] := Nat.add_modEq_left
  have h₁ := (ht.mul_left a).add_right 1
  have h₂ := (h₁.mul_left b).add_right 1
  have h : forms a b (l + t) ≡ forms a b t [MOD l] := (ht.mul h₁).mul h₂
  have hd : l ∣ forms a b (l + t) ↔ l ∣ forms a b t := h.dvd_iff (dvd_refl l)
  simp only [hit, hd]

private theorem unit_sub {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) : |x - y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

private theorem trial_agrees (a b d e t : ℕ) (hd : d < t) (he : e < t) :
    trial (forms a b) d t * trial (forms a b) e t =
      hit a b (Nat.lcm d e) t := by
  have h (k : ℕ) (hk : k < t) :
      trial (forms a b) k t = if k ∣ forms a b t then (1 : ℝ) else 0 := by
    by_cases h1 : k = 1
    · simp [trial, h1]
    · simp [trial, h1, hk]
  rw [h d hd, h e he]
  have hl : Nat.lcm d e ∣ forms a b t ↔ d ∣ forms a b t ∧ e ∣ forms a b t :=
    ⟨fun hdiv => ⟨dvd_trans (Nat.dvd_lcm_left d e) hdiv,
      dvd_trans (Nat.dvd_lcm_right d e) hdiv⟩,
      fun hdiv => Nat.lcm_dvd hdiv.1 hdiv.2⟩
  simp only [hit, hl]
  by_cases hu : d ∣ forms a b t <;> by_cases hv : e ∣ forms a b t <;> simp [hu, hv]

/-- Uniform remainder estimate for all pairs of trial divisors. -/
theorem error_le (X a b J d e : ℕ) (hd : 1 ≤ d ∧ d ≤ J) (he : 1 ≤ e ∧ e ≤ J) :
    |residual (trialRange X a b) (forms a b) ((trialRange X a b).card : ℝ)
      (residueDensity a b) d e| ≤ 10 * (J : ℝ)^2 := by
  let l := Nat.lcm d e
  let D := residueDensity a b d e
  let N := (2 * X) / (a * b) + 1
  let f := fun t => hit a b l t - D
  let g := fun t => if 3 ≤ t then
    trial (forms a b) d t * trial (forms a b) e t - D else 0
  have hlprod : l ∣ d * e := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hl : 0 < l := Nat.pos_of_dvd_of_pos hlprod (Nat.mul_pos hd.1 he.1)
  have hlR : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hhit (t : ℕ) : 0 ≤ hit a b l t ∧ hit a b l t ≤ 1 := by
    unfold hit
    split_ifs <;> norm_num
  have hD : D = (∑ t ∈ Finset.range l, hit a b l t) / (l : ℝ) := by
    change (((Finset.range l).filter (fun t => l ∣ forms a b t)).card : ℝ) / (l : ℝ) = _
    unfold hit
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hDrange : 0 ≤ D ∧ D ≤ 1 := by
    rw [hD]
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun t _ => (hhit t).1) hlR.le
    · apply (div_le_one hlR).mpr
      calc
        _ ≤ ∑ _t ∈ Finset.range l, (1 : ℝ) := Finset.sum_le_sum fun t _ => (hhit t).2
        _ = _ := by simp
  have hzero : (∑ t ∈ Finset.range l, f t) = 0 := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
      sub_eq_zero, mul_comm (l : ℝ) D]
    exact (div_eq_iff hlR.ne').mp hD.symm
  have hper (t : ℕ) : f (l + t) = f t := by simp only [f, hit_shift]
  have hf (t : ℕ) : |f t| ≤ 1 := unit_sub (hhit t) hDrange
  have hg (t : ℕ) : |g t| ≤ 1 := by
    by_cases ht : 3 ≤ t
    · simp only [g, if_pos ht]
      refine unit_sub ?_ hDrange
      unfold trial
      split_ifs <;> norm_num
    · simp [g, ht]
  have hagree (t : ℕ) (ht : J + 3 ≤ t) : g t = f t := by
    have h3 : 3 ≤ t := by omega
    simp only [g, if_pos h3, f, l, trial_agrees a b d e t (by omega) (by omega)]
  have hΩ : trialRange X a b = (Finset.range N).filter (fun t => 3 ≤ t) := by
    ext t
    simp only [trialRange, N, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  have hsum : residual (trialRange X a b) (forms a b) ((trialRange X a b).card : ℝ)
      (residueDensity a b) d e = ∑ t ∈ Finset.range N, g t := by
    dsimp only [residual, pairMoment, g, D]
    rw [← Finset.sum_filter, ← hΩ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hlJ : l ≤ J^2 := by
    calc
      _ ≤ d * e := Nat.le_of_dvd (Nat.mul_pos hd.1 he.1) hlprod
      _ ≤ J * J := Nat.mul_le_mul hd.2 he.2
      _ = _ := (pow_two J).symm
  have hlJ' : (l : ℝ) ≤ (J : ℝ)^2 := by exact_mod_cast hlJ
  have hJ : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hd.1.trans hd.2
  rw [hsum]
  refine (initial_segment f g (J + 3) N hf hg hagree).trans ?_
  refine (add_le_add le_rfl (periods_bound l hl f hper hzero hf N)).trans ?_
  push_cast
  nlinarith only [hlJ', hJ, sq_nonneg ((J : ℝ) - 1)]

end FrontierPrime.TW
end
