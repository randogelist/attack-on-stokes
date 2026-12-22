import AnnihilatorPNT.Spine.LowerBound

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace AnnihilatorPNT

/-- Only one-sided dips at unbounded cutoffs are requested. -/
def Dips (s : Family) : Prop :=
  ∀ P : Poly, Nonconstant P → ∀ T : ℝ, ∃ Y : ℝ, T ≤ Y ∧
    cutoff (W s (harmonicPhase P)) Y < Real.log 2 / 96

/-- An arithmetic version with integer cutoffs, finite sums and no integral. -/
def FiniteTests (s : Family) : Prop :=
  ∀ P : Poly, Nonconstant P → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    W s (harmonicPhase P) n < Real.log 2 / 96 * (n : ℝ)

theorem dips_of_vanishing {s : Family} (h : AllVanish s) : Dips s := by
  intro P hp T
  have hc : 0 < Real.log 2 / 96 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have he : ∀ᶠ Y in atTop, cutoff (W s (harmonicPhase P)) Y < Real.log 2 / 96 :=
    Filter.Tendsto.eventually (h P hp) (gt_mem_nhds hc)
  exact ((eventually_ge_atTop T).and he).exists

theorem independence_of_dips {s : Family} (hs : Thin s) (h : Dips s) :
    AlgebraicIndependent ℚ oddZeta := by
  apply algebraicIndependent_iff.mpr
  intro P hz
  by_contra hn
  have hp := nonconstant_of_relation hn hz
  have hr := harmonic_polynomial_rate P
  have hzero : zetaValue P = 0 := hz
  rw [hzero] at hr
  have hc : 0 < Real.log 2 / 96 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (cutoff_lower (F := W s (harmonicPhase P)) (stair_integrable _) hc (zero_phase_lower hs hr))
  obtain ⟨Y, hY, hsmall⟩ := h P hp T
  exact (not_lt_of_ge (hT Y hY)) hsmall

theorem finite_tests_of_independence {s : Family}
    (hv : LinearEquidistribution) (hs : Thin s) (hi : AlgebraicIndependent ℚ oddZeta) :
    FiniteTests s := by
  intro P hp N
  have hc : 0 < Real.log 2 / 96 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have h := slope_irrational hv hs (harmonic_polynomial_rate P)
    (irrational_of_independence hi hp)
  have he : ∀ᶠ x : ℝ in atTop, W s (harmonicPhase P) x / x < Real.log 2 / 96 :=
    Filter.Tendsto.eventually h (gt_mem_nhds hc)
  obtain ⟨T, hT⟩ := eventually_atTop.mp he
  obtain ⟨n, hn⟩ := exists_nat_gt (max T (N : ℝ))
  have hN : (N : ℝ) < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hn₀ : 0 < (n : ℝ) := (Nat.cast_nonneg N).trans_lt hN
  exact ⟨n, by exact_mod_cast hN.le,
    (div_lt_iff₀ hn₀).mp (hT n ((le_max_left _ _).trans hn.le))⟩

theorem independence_of_finite_tests {s : Family} (hs : Thin s) (h : FiniteTests s) :
    AlgebraicIndependent ℚ oddZeta := by
  apply algebraicIndependent_iff.mpr
  intro P hz
  by_contra hn
  have hp := nonconstant_of_relation hn hz
  have hr := harmonic_polynomial_rate P
  have hzero : zetaValue P = 0 := hz
  rw [hzero] at hr
  obtain ⟨T, hT⟩ := eventually_atTop.mp (zero_phase_lower hs hr)
  obtain ⟨N, hN⟩ := exists_nat_gt T
  obtain ⟨n, hn', hsmall⟩ := h P hp N
  exact (not_lt_of_ge (hT n (hN.le.trans (Nat.cast_le.mpr hn')))) hsmall

end AnnihilatorPNT

end
