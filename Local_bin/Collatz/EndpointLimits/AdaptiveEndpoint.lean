import InitialValuation
import EndpointFinite

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section
open Filter
open scoped BigOperators Topology

namespace AdaptiveEndpoint

def block (m : ℕ) : ℕ := sOrbit (160 * m) m

def blockIter : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => block (blockIter k m)

def clock : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => clock k m + 160 * blockIter k m

theorem blockIter_pos (k : ℕ) {m : ℕ} (hm : 0 < m) : 0 < blockIter k m := by
  induction k with
  | zero => exact hm
  | succ k ih => exact sOrbit_pos _ ih

theorem clock_ge_index (k : ℕ) {m : ℕ} (hm : 0 < m) : k ≤ clock k m := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    have hp := blockIter_pos k hm
    simp only [clock]
    omega

theorem clock_ge_start {k m : ℕ} (hk : 0 < k) : m ≤ clock k m := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simp [clock, blockIter]; omega
    | succ k ih =>
      simp only [clock] at ih ⊢
      omega

theorem blockIter_eq_sOrbit (k m : ℕ) : blockIter k m = sOrbit (clock k m) m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sOrbit (160 * blockIter k m) (blockIter k m) =
      sOrbit (clock k m + 160 * blockIter k m) m
    conv_lhs => arg 2; rw [ih]
    rw [Nat.add_comm (clock k m), sOrbit_add]

def endpoint (k u : ℕ) : ℕ := blockIter k (syracuse u)
def futureClock (k u : ℕ) : ℕ := clock k (syracuse u)
def totalClock (k u : ℕ) : ℕ := 1 + futureClock k u

def adaptiveResidual (k u : ℕ) : ℝ :=
  (valuation u : ℝ) - (valuationSum (futureClock k u) (syracuse u) : ℝ) /
    (futureClock k u : ℝ)

def stoppedResidual (k u : ℕ) : ℝ :=
  (valuation u : ℝ) - (valuationSum (totalClock k u) u : ℝ) / (totalClock k u : ℝ)

def adaptiveEpsilon (X k : ℕ) : ℝ :=
  endpointEpsilon (starts X) rawWeight (endpoint k) (adaptiveResidual k)

def stoppedEpsilon (X k : ℕ) : ℝ :=
  endpointEpsilon (starts X) rawWeight (endpoint k) (stoppedResidual k)

def survivorIndicator (k u : ℕ) : ℝ := if endpoint k u ≠ 1 then 1 else 0

def survivorWeight (X k : ℕ) : ℝ :=
  ∑ u ∈ starts X, rawWeight u * survivorIndicator k u

def survivorMass (X k : ℕ) : ℝ := survivorWeight X k / W X

def gap : ℝ := stepGap / Real.log 2

theorem gap_pos : 0 < gap := div_pos stepGap_pos (Real.log_pos (by norm_num))

theorem futureClock_pos {k : ℕ} (hk : 0 < k) (u : ℕ) : 0 < futureClock k u :=
  lt_of_lt_of_le hk (clock_ge_index k (syracuse_pos u))

theorem endpoint_eq_orbit (k u : ℕ) :
    endpoint k u = sOrbit (futureClock k u) (syracuse u) :=
  blockIter_eq_sOrbit k (syracuse u)

theorem stopped_residual_factor {k : ℕ} (hk : 0 < k) (u : ℕ) :
    stoppedResidual k u =
      ((futureClock k u : ℝ) / ((futureClock k u : ℝ) + 1)) * adaptiveResidual k u := by
  have hs : (futureClock k u : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (futureClock_pos hk u))
  have ht : (futureClock k u : ℝ) + 1 ≠ 0 := by positivity
  unfold stoppedResidual totalClock adaptiveResidual
  simp only [Nat.add_comm 1 (futureClock k u), valuationSum_succ_first,
    Nat.cast_add, Nat.cast_one]
  field_simp [hs, ht] <;> ring

theorem survivorIndicator_nonneg (k u : ℕ) : 0 ≤ survivorIndicator k u := by
  unfold survivorIndicator
  split_ifs <;> norm_num

theorem survivorMass_nonneg (X k : ℕ) : 0 ≤ survivorMass X k := by
  apply div_nonneg _ (W_nonneg X)
  exact Finset.sum_nonneg (fun u _ => mul_nonneg (rawWeight_nonneg u)
    (survivorIndicator_nonneg k u))

/-- A uniform clock error. It uses only log(a*m)<=a*m-1 and the two clock lower bounds. -/
theorem clock_error_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k m : ℕ, K ≤ k → 0 < m →
      Real.log (m : ℝ) / ((clock k m : ℝ) * Real.log 2) ≤ ε := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let c : ℝ := ε * Real.log 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let C : ℝ := |Real.log c| + 1
  obtain ⟨N, hN⟩ := exists_nat_gt (C / c)
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  intro k m hk hm
  have hk1 : 0 < k := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast (le_trans (le_max_left _ _) hk)
  have hCk : C ≤ c * (k : ℝ) := by
    have hn := (div_lt_iff₀ hc).mp hN
    have := mul_le_mul_of_nonneg_left hNk (le_of_lt hc)
    nlinarith
  have hlinear : Real.log (m : ℝ) ≤ c * (m : ℝ) + C := by
    have hb := Real.log_le_sub_one_of_pos (mul_pos hc hmR)
    rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hmR)] at hb
    have hab := neg_abs_le (Real.log c)
    dsimp [C]
    linarith
  have hmClock : (m : ℝ) ≤ clock k m := by exact_mod_cast clock_ge_start hk1
  have hkClock : (k : ℝ) ≤ clock k m := by exact_mod_cast clock_ge_index k hm
  have hc1 := mul_le_mul_of_nonneg_left hmClock (le_of_lt hc)
  have hc2 := mul_le_mul_of_nonneg_left hkClock (le_of_lt hc)
  have hclock : (0 : ℝ) < clock k m := by
    exact_mod_cast lt_of_lt_of_le hk1 (clock_ge_index k hm)
  apply (div_le_iff₀ (mul_pos hclock hlog)).mpr
  have he : 2 * c = ε * Real.log 2 := by dsimp [c]; ring
  calc
    Real.log (m : ℝ) ≤ 2 * c * (clock k m : ℝ) := by linarith
    _ = ε * ((clock k m : ℝ) * Real.log 2) := by rw [he]; ring

/-- Finite trajectory inequality at the literal adaptive endpoint. -/
theorem adaptiveResidual_lower {k : ℕ} (hk : 0 < k) (u : ℕ)
    {ε : ℝ}
    (herr : Real.log (syracuse u : ℝ) /
      ((futureClock k u : ℝ) * Real.log 2) ≤ ε) :
    gap * survivorIndicator k u + (valuation u : ℝ) - 2 - ε ≤ adaptiveResidual k u := by
  have hT : (0 : ℝ) < futureClock k u := by exact_mod_cast futureClock_pos hk u
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hb := finite_survivor_budget (T := futureClock k u) (syracuse_pos u) (syracuse_odd u)
  rw [← endpoint_eq_orbit] at hb
  change stepGap * (futureClock k u : ℝ) * survivorIndicator k u ≤ _ at hb
  have hscaled : gap * survivorIndicator k u ≤
      Real.log (syracuse u : ℝ) / ((futureClock k u : ℝ) * Real.log 2) +
        2 - (valuationSum (futureClock k u) (syracuse u) : ℝ) / (futureClock k u : ℝ) := by
    have hD : 0 < (futureClock k u : ℝ) * Real.log 2 := mul_pos hT hl
    have hg : gap * Real.log 2 = stepGap := by
      change (stepGap / Real.log 2) * Real.log 2 = stepGap
      exact div_mul_cancel₀ _ (ne_of_gt hl)
    have hA :
        (Real.log (syracuse u : ℝ) / ((futureClock k u : ℝ) * Real.log 2)) *
          ((futureClock k u : ℝ) * Real.log 2) = Real.log (syracuse u : ℝ) :=
      div_mul_cancel₀ _ (ne_of_gt hD)
    have hV :
        ((valuationSum (futureClock k u) (syracuse u) : ℝ) / (futureClock k u : ℝ)) *
          (futureClock k u : ℝ) = (valuationSum (futureClock k u) (syracuse u) : ℝ) :=
      div_mul_cancel₀ _ (ne_of_gt hT)
    suffices hmul :
        (gap * survivorIndicator k u) * ((futureClock k u : ℝ) * Real.log 2) ≤
          (Real.log (syracuse u : ℝ) / ((futureClock k u : ℝ) * Real.log 2) +
            2 - (valuationSum (futureClock k u) (syracuse u) : ℝ) / (futureClock k u : ℝ)) *
            ((futureClock k u : ℝ) * Real.log 2) by
      have hdiv := (div_le_iff₀ hD).mpr hmul
      rw [mul_div_assoc, div_self (ne_of_gt hD), mul_one] at hdiv
      exact hdiv
    calc
      (gap * survivorIndicator k u) * ((futureClock k u : ℝ) * Real.log 2) =
          (gap * Real.log 2) * (futureClock k u : ℝ) * survivorIndicator k u := by ring
      _ = stepGap * (futureClock k u : ℝ) * survivorIndicator k u := by rw [hg]
      _ ≤ Real.log (syracuse u : ℝ) +
          (2 * (futureClock k u : ℝ) -
            (valuationSum (futureClock k u) (syracuse u) : ℝ)) * Real.log 2 := hb
      _ = (Real.log (syracuse u : ℝ) / ((futureClock k u : ℝ) * Real.log 2)) *
          ((futureClock k u : ℝ) * Real.log 2) +
          (2 * (futureClock k u : ℝ) -
            ((valuationSum (futureClock k u) (syracuse u) : ℝ) / (futureClock k u : ℝ)) *
              (futureClock k u : ℝ)) * Real.log 2 := by rw [hA, hV]
      _ = (Real.log (syracuse u : ℝ) / ((futureClock k u : ℝ) * Real.log 2) +
          2 - (valuationSum (futureClock k u) (syracuse u) : ℝ) / (futureClock k u : ℝ)) *
          ((futureClock k u : ℝ) * Real.log 2) := by ring
  unfold adaptiveResidual
  linarith

/-- No preimage defect estimate is assumed: the full retained mean controls mass. -/
theorem adaptive_mass_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ X k : ℕ, X₀ ≤ X → K₀ ≤ k → 0 < X →
      gap * survivorMass X k ≤ adaptiveEpsilon X k + 2 * ε := by
  obtain ⟨X₀, hX₀⟩ := initialMean_eventually_ge ε hε
  obtain ⟨K₀, hK₀, herr⟩ := clock_error_uniform ε hε
  refine ⟨X₀, K₀, hK₀, ?_⟩
  intro X k hX hk hXp
  have hkp : 0 < k := by omega
  have hW := W_pos hXp
  have hi : (2 - ε) * W X ≤ initialWeight X :=
    (le_div_iff₀ hW).mp (hX₀ X hX)
  have hs : gap * survivorWeight X k + initialWeight X - (2 + ε) * W X ≤
      ∑ u ∈ starts X, rawWeight u * adaptiveResidual k u := by
    calc
      _ = ∑ u ∈ starts X, rawWeight u *
          (gap * survivorIndicator k u + (valuation u : ℝ) - 2 - ε) := by
        unfold survivorWeight initialWeight W
        rw [Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ ≤ _ := Finset.sum_le_sum (fun u _ =>
        mul_le_mul_of_nonneg_left
          (adaptiveResidual_lower hkp u (herr k (syracuse u) hk (syracuse_pos u)))
          (rawWeight_nonneg u))
  have he := mean_residual_le_epsilon (starts X) rawWeight (endpoint k)
    (adaptiveResidual k) (fun u _ => rawWeight_nonneg u) hW
  change (∑ u ∈ starts X, rawWeight u * adaptiveResidual k u) / W X ≤
    adaptiveEpsilon X k at he
  have he' := (div_le_iff₀ hW).mp he
  unfold survivorMass
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hW).mpr
  nlinarith

end AdaptiveEndpoint
