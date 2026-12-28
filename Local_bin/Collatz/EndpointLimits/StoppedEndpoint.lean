import ValuationMoment
import AdaptiveEndpoint
import EndpointScaling

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

noncomputable section
open Filter
open scoped Topology

namespace AdaptiveEndpoint

theorem residual_eventually_ge_neg_three :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k u : ℕ, K ≤ k → -3 ≤ adaptiveResidual k u := by
  obtain ⟨K, hK, herr⟩ := clock_error_uniform 1 (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro k u hk
  have h := adaptiveResidual_lower (by omega : 0 < k) u
    (herr k (syracuse u) hk (syracuse_pos u))
  have hv : (0 : ℝ) ≤ valuation u := Nat.cast_nonneg _
  have hi := mul_nonneg gap_pos.le (survivorIndicator_nonneg k u)
  linarith

theorem residual_comparisons {k : ℕ} (hk : 0 < k) (u : ℕ)
    (hg : -3 ≤ adaptiveResidual k u) :
    stoppedResidual k u ≤ adaptiveResidual k u + 3 / (k : ℝ) ∧
    adaptiveResidual k u ≤ (1 + 1 / (k : ℝ)) * stoppedResidual k u + 3 / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : (0 : ℝ) < futureClock k u := by exact_mod_cast futureClock_pos hk u
  have hks : (k : ℝ) ≤ futureClock k u := by
    exact_mod_cast clock_ge_index k (syracuse_pos u)
  have hd : (0 : ℝ) < (futureClock k u : ℝ) + 1 := by positivity
  have hm : stoppedResidual k u * ((futureClock k u : ℝ) + 1) =
      (futureClock k u : ℝ) * adaptiveResidual k u := by
    rw [stopped_residual_factor hk]
    field_simp [ne_of_gt hd] <;> ring
  have hgs : -3 ≤ stoppedResidual k u := by
    have hfactor_nonneg :
        0 ≤ (futureClock k u : ℝ) / ((futureClock k u : ℝ) + 1) :=
      div_nonneg hs.le hd.le
    have hfactor_le_one :
        (futureClock k u : ℝ) / ((futureClock k u : ℝ) + 1) ≤ 1 :=
      (div_le_one hd).mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_left hg hfactor_nonneg
    rw [stopped_residual_factor hk]
    nlinarith
  have hdiff1 : stoppedResidual k u - adaptiveResidual k u =
      -adaptiveResidual k u / ((futureClock k u : ℝ) + 1) := by
    apply (eq_div_iff (ne_of_gt hd)).mpr
    nlinarith
  have hdiff2 : adaptiveResidual k u - stoppedResidual k u =
      stoppedResidual k u / (futureClock k u : ℝ) := by
    apply (eq_div_iff (ne_of_gt hs)).mpr
    nlinarith
  constructor
  · have h1 := div_le_div_of_nonneg_right (show -adaptiveResidual k u ≤ 3 by linarith) hd.le
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) hkR
      (show (k : ℝ) ≤ (futureClock k u : ℝ) + 1 by linarith)
    rw [← hdiff1] at h1
    linarith
  · have h1 := div_le_div_of_nonneg_right
      (show stoppedResidual k u ≤ stoppedResidual k u + 3 by linarith) hs.le
    have h2 := div_le_div_of_nonneg_left
      (show 0 ≤ stoppedResidual k u + 3 by linarith) hkR hks
    rw [← hdiff2] at h1
    have he : stoppedResidual k u + (stoppedResidual k u + 3) / (k : ℝ) =
        (1 + 1 / (k : ℝ)) * stoppedResidual k u + 3 / (k : ℝ) := by ring
    linarith

theorem epsilon_eventual_comparisons :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ X k : ℕ, 0 < X → K ≤ k →
      (stoppedEpsilon X k ≤ adaptiveEpsilon X k + 3 / (k : ℝ)) ∧
      (adaptiveEpsilon X k ≤ 2 * stoppedEpsilon X k + 3 / (k : ℝ)) := by
  obtain ⟨K, hK, hg⟩ := residual_eventually_ge_neg_three
  refine ⟨K, hK, ?_⟩
  intro X k hX hk
  have hkp : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkp
  have hw := fun u (_ : u ∈ starts X) => rawWeight_nonneg u
  have hW := W_pos hX
  constructor
  · exact endpointEpsilon_mono_add (starts X) rawWeight (endpoint k)
      (stoppedResidual k) (adaptiveResidual k) (3 / (k : ℝ)) hw hW
      (by positivity) (fun u _ => (residual_comparisons hkp u (hg k u hk)).1)
  · have h := endpointEpsilon_mono_add (starts X) rawWeight (endpoint k)
      (adaptiveResidual k) (fun u => (1 + 1 / (k : ℝ)) * stoppedResidual k u)
      (3 / (k : ℝ)) hw hW (by positivity)
      (fun u _ => (residual_comparisons hkp u (hg k u hk)).2)
    rw [endpointEpsilon_smul_nonneg _ _ _ _ _ hw (by positivity)] at h
    change adaptiveEpsilon X k ≤ (1 + 1 / (k : ℝ)) * stoppedEpsilon X k + 3 / (k : ℝ) at h
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hi : 1 / (k : ℝ) ≤ 1 := (div_le_one hkR).mpr hk1
    have he : 0 ≤ stoppedEpsilon X k := endpointEpsilon_nonneg _ _ _ _
    nlinarith

theorem endpoint_limits_equivalent {X k : ℕ → ℕ}
    (hX : ∀ j, 0 < X j) (hk : Tendsto k atTop atTop) :
    Tendsto (fun j => adaptiveEpsilon (X j) (k j)) atTop (𝓝 0) ↔
    Tendsto (fun j => stoppedEpsilon (X j) (k j)) atTop (𝓝 0) := by
  obtain ⟨K, _, hb⟩ := epsilon_eventual_comparisons
  have he : Tendsto (fun j => 3 / (k j : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hk).const_div_atTop 3
  constructor
  · intro ha
    have ht : Tendsto (fun j => adaptiveEpsilon (X j) (k j) + 3 / (k j : ℝ))
        atTop (𝓝 0) := by simpa using ha.add he
    apply squeeze_zero' (Eventually.of_forall (fun j => endpointEpsilon_nonneg _ _ _ _)) _ ht
    filter_upwards [hk.eventually (eventually_ge_atTop K)] with j hj
    exact (hb (X j) (k j) (hX j) hj).1
  · intro hs
    have ht : Tendsto (fun j => 2 * stoppedEpsilon (X j) (k j) + 3 / (k j : ℝ))
        atTop (𝓝 0) := by simpa using (hs.const_mul 2).add he
    apply squeeze_zero' (Eventually.of_forall (fun j => endpointEpsilon_nonneg _ _ _ _)) _ ht
    filter_upwards [hk.eventually (eventually_ge_atTop K)] with j hj
    exact (hb (X j) (k j) (hX j) hj).2

end AdaptiveEndpoint

namespace AdaptiveEndpoint

/-- The refined comparison retains the coefficient tending to one. -/
theorem epsilon_eventual_fine_comparisons :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ X k : ℕ, 0 < X → K ≤ k →
      (stoppedEpsilon X k ≤ adaptiveEpsilon X k + 3 / (k : ℝ)) ∧
      (adaptiveEpsilon X k ≤
        (1 + 1 / (k : ℝ)) * stoppedEpsilon X k + 3 / (k : ℝ)) := by
  obtain ⟨K, hK, hg⟩ := residual_eventually_ge_neg_three
  refine ⟨K, hK, ?_⟩
  intro X k hX hk
  have hkp : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkp
  have hw := fun u (_ : u ∈ starts X) => rawWeight_nonneg u
  have hW := W_pos hX
  constructor
  · exact endpointEpsilon_mono_add (starts X) rawWeight (endpoint k)
      (stoppedResidual k) (adaptiveResidual k) (3 / (k : ℝ)) hw hW
      (by positivity) (fun u _ => (residual_comparisons hkp u (hg k u hk)).1)
  · have h := endpointEpsilon_mono_add (starts X) rawWeight (endpoint k)
      (adaptiveResidual k) (fun u => (1 + 1 / (k : ℝ)) * stoppedResidual k u)
      (3 / (k : ℝ)) hw hW (by positivity)
      (fun u _ => (residual_comparisons hkp u (hg k u hk)).2)
    rw [endpointEpsilon_smul_nonneg _ _ _ _ _ hw (by positivity)] at h
    exact h

theorem adaptiveResidual_le_valuation (k u : ℕ) :
    adaptiveResidual k u ≤ (valuation u : ℝ) := by
  unfold adaptiveResidual
  have h : 0 ≤ (valuationSum (futureClock k u) (syracuse u) : ℝ) /
      (futureClock k u : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

theorem stoppedResidual_le_valuation (k u : ℕ) :
    stoppedResidual k u ≤ (valuation u : ℝ) := by
  unfold stoppedResidual
  have h : 0 ≤ (valuationSum (totalClock k u) u : ℝ) / (totalClock k u : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

end AdaptiveEndpoint

namespace AdaptiveEndpoint

/-- Once the endpoint norm is bounded, the exact clock rescaling yields
an additive comparison with a vanishing uniform error. -/
theorem epsilon_eventual_abs_comparison_of_bound (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ X k : ℕ, 0 < X → stoppedEpsilon X k ≤ C) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ X k : ℕ, 0 < X → K ≤ k →
      |stoppedEpsilon X k - adaptiveEpsilon X k| ≤ (C + 3) / (k : ℝ) := by
  obtain ⟨K, hK, hcomp⟩ := epsilon_eventual_fine_comparisons
  refine ⟨K, hK, ?_⟩
  intro X k hX hk
  obtain ⟨hsa, has⟩ := hcomp X k hX hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hupper := hb X k hX
  have hprod := mul_le_mul_of_nonneg_left hupper (show 0 ≤ 1 / (k : ℝ) by positivity)
  have hdiv : 3 / (k : ℝ) ≤ (C + 3) / (k : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hkR.le
  have heq : (C + 3) / (k : ℝ) = (1 / (k : ℝ)) * C + 3 / (k : ℝ) := by ring
  apply abs_le.mpr
  constructor
  · rw [heq]
    nlinarith
  · linarith

end AdaptiveEndpoint

namespace AdaptiveEndpoint

open scoped BigOperators

/-- A uniform endpoint bound derived from the actual arithmetic valuation
second moment. This is independent of the cutoff and orbit horizon. -/
theorem adaptiveEpsilon_le_ten (X k : ℕ) (hX : 0 < X) :
    adaptiveEpsilon X k ≤ 10 := by
  apply endpointEpsilon_le_of_source_envelope (starts X) rawWeight (endpoint k)
    (adaptiveResidual k) (fun u => (valuation u : ℝ)) 10
    (fun u _ => rawWeight_nonneg u) (W_pos hX) (by norm_num)
    (fun u _ => adaptiveResidual_le_valuation k u)
  have hm := initial_second_moment_le X
  change _ ≤ (10 : ℝ)^2 * W X
  nlinarith [W_nonneg X]

theorem stoppedEpsilon_le_ten (X k : ℕ) (hX : 0 < X) :
    stoppedEpsilon X k ≤ 10 := by
  apply endpointEpsilon_le_of_source_envelope (starts X) rawWeight (endpoint k)
    (stoppedResidual k) (fun u => (valuation u : ℝ)) 10
    (fun u _ => rawWeight_nonneg u) (W_pos hX) (by norm_num)
    (fun u _ => stoppedResidual_le_valuation k u)
  have hm := initial_second_moment_le X
  change _ ≤ (10 : ℝ)^2 * W X
  nlinarith [W_nonneg X]

/-- Derived uniform comparison of the two actual endpoint certificates.
The constant 13 is conservative; no comparison hypothesis is assumed. -/
theorem epsilon_eventual_abs_comparison :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ X k : ℕ, 0 < X → K ≤ k →
      |stoppedEpsilon X k - adaptiveEpsilon X k| ≤ 13 / (k : ℝ) := by
  have h := epsilon_eventual_abs_comparison_of_bound 10 (by norm_num)
    stoppedEpsilon_le_ten
  norm_num at h ⊢
  exact h

end AdaptiveEndpoint
