import MasterPackage.UniversalForcedHVRPairBudget_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set Metric
open scoped BigOperators Topology

namespace MasterPackage.UniversalHVRExactRadius

open LanglandsAssembly
open LanglandsAssembly.GrandRHTaylorObstruction
open LanglandsAssembly.GrandRHAxiomTransport
open MasterPackage.UniversalForcedHVRPairBudget

/-!
# Exact clipped Cayley zero radius from cofinal HVR pair budgets

Source-only candidate. The target sequence must differ from the actual
logarithmic Taylor coefficients by a bounded amount. The source sequence
must converge to that target at every fixed coefficient.

The two-sided radius formula is analytic: it does not supply the
arithmetic mass budget, and it does not imply a finite decision procedure
for zero-freeness. All radii are clipped at one, the domain of holomorphy.

No project-specific axiom is declared or invoked as a proof input.
-/

def HasCofinalRadiusBudget (c : ℕ → ℕ → ℂ) (r : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ CofinalPairBudgetAt c r M

theorem COFINAL_RADIUS_BUDGET_IFF_TARGET_BOUND
    (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ) (r : ℝ)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k))) :
    HasCofinalRadiusBudget c r ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, 0 < k → ‖radiusWeight r d k‖ ≤ M := by
  constructor
  · rintro ⟨M, hM, hb⟩
    exact ⟨M, hM, TARGET_RADIUS_BOUND_OF_COFINAL_PAIRS c d r M hM hm hb⟩
  · rintro ⟨M, hM, hb⟩
    exact ⟨M + 1, by linarith,
      COFINAL_PAIRS_OF_TARGET_BOUND_WITH_SLACK c d r M 1 hM
        zero_lt_one hm hb⟩

/-- On any strictly interior circle of a zero-free disk, the logarithmic
Taylor coefficients have a uniform weighted bound by Cauchy's estimate. -/
theorem LOG_TAYLOR_BOUND_OF_ZERO_FREE_LARGER_DISK
    (F : ℂ → ℂ) (r R : ℝ)
    (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hfree : ∀ z ∈ ball (0 : ℂ) R, F z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖logarithmicTaylor F k‖ * r ^ k ≤ C := by
  let G : ℂ → ℂ := fun z => deriv F z / F z
  have hG : AnalyticOnNhd ℂ G (ball 0 R) := by
    intro z hz
    have ha := hF z (ball_subset_ball hR hz)
    exact ha.deriv.div ha (hfree z hz)
  have hd : DiffContOnCl ℂ G (ball 0 r) :=
    hG.differentiableOn.diffContOnCl_ball (closedBall_subset_ball hrR)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hd.continuousOn_ball.mono sphere_subset_closedBall)
  let C : ℝ := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hs : ∀ z ∈ sphere (0 : ℂ) r, ‖G z‖ ≤ C :=
    fun z hz => (hB z hz).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro k
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    k hr hd hs
  have hfac : 0 < (Nat.factorial k : ℝ) := by positivity
  have hcoef : ‖logarithmicTaylor F k‖ ≤ C / r ^ k := by
    unfold logarithmicTaylor
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hfac).2
    calc
      ‖iteratedDeriv k (fun w : ℂ => deriv F w / F w) 0‖
          = ‖iteratedDeriv k G 0‖ := rfl
      _ ≤ (Nat.factorial k : ℝ) * C / r ^ k := hder
      _ = (C / r ^ k) * (Nat.factorial k : ℝ) := by ring
  exact (le_div_iff₀ (pow_pos hr k)).mp hcoef

/-- Recover cofinal source budgets on every smaller radius. This reverse
direction needs no source holomorphy or uniform-in-conductor hypothesis. -/
theorem COFINAL_BUDGET_OF_ZERO_FREE_LARGER_DISK
    (F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hfree : ∀ z ∈ ball (0 : ℂ) R, F z ≠ 0)
    (D : ℝ) (hD : 0 ≤ D)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k))) :
    HasCofinalRadiusBudget c r := by
  obtain ⟨C, hC, hc⟩ :=
    LOG_TAYLOR_BOUND_OF_ZERO_FREE_LARGER_DISK F r R hr hrR hR hF hfree
  apply (COFINAL_RADIUS_BUDGET_IFF_TARGET_BOUND c d r hm).2
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro k _
  rw [norm_radiusWeight r hr.le d k]
  have htri := norm_le_norm_sub_add (d k) (logarithmicTaylor F k)
  rw [norm_sub_rev] at htri
  have hr1 : r ≤ 1 := hrR.le.trans hR
  calc
    _ ≤ (‖logarithmicTaylor F k - d k‖ +
          ‖logarithmicTaylor F k‖) * r ^ k :=
      mul_le_mul_of_nonneg_right htri (pow_nonneg hr.le _)
    _ = ‖logarithmicTaylor F k - d k‖ * r ^ k +
          ‖logarithmicTaylor F k‖ * r ^ k := by ring
    _ ≤ D * r ^ k + C :=
      add_le_add (mul_le_mul_of_nonneg_right (htail k) (pow_nonneg hr.le _))
        (hc k)
    _ ≤ D * 1 + C :=
      add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1 _) hD) _
    _ = C + D := by ring

/-- Exact open-disk criterion using all strictly smaller radii.
The boundary radius itself is deliberately not included. -/
theorem ZERO_FREE_DISK_IFF_INTERIOR_COFINAL_BUDGETS
    (F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (hF : AnalyticOnNhd ℂ F (ball 0 1)) (h0 : F 0 ≠ 0)
    (D : ℝ) (hD : 0 ≤ D)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k))) :
    (∀ z ∈ ball (0 : ℂ) R, F z ≠ 0) ↔
      ∀ r : ℝ, 0 < r → r < R → HasCofinalRadiusBudget c r := by
  constructor
  · intro h r hr hrR
    exact COFINAL_BUDGET_OF_ZERO_FREE_LARGER_DISK F c d r R
      hr hrR hR1 hF h D hD htail hm
  · intro h z hz
    have hzR : ‖z‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hz
    let r : ℝ := (‖z‖ + R) / 2
    have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
    have hrR : r < R := by dsimp [r]; linarith
    have hzmem : z ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right]
      dsimp [r]
      linarith
    obtain ⟨M, hM, hb⟩ := h r hr hrR
    exact DISK_ZERO_EXCLUSION_OF_COFINAL_HVR_PAIRS F c d r M D
      hr (hrR.le.trans hR1) hM hD hF h0 htail hm hb z hzmem

def budgetRadii (c : ℕ → ℕ → ℂ) : Set ℝ :=
  {r | r = 0 ∨ (0 < r ∧ r < 1 ∧ HasCofinalRadiusBudget c r)}

def clippedZeroRadii (F : ℂ → ℂ) : Set ℝ :=
  {r | r = 1 ∨ ∃ z : ℂ, z ∈ ball (0 : ℂ) 1 ∧ F z = 0 ∧ r = ‖z‖}

def hvrRadius (c : ℕ → ℕ → ℂ) : ℝ := sSup (budgetRadii c)

def cayleyZeroRadius (F : ℂ → ℂ) : ℝ := sInf (clippedZeroRadii F)

theorem budgetRadii_nonempty (c : ℕ → ℕ → ℂ) : (budgetRadii c).Nonempty :=
  ⟨0, Or.inl rfl⟩

theorem budgetRadii_bddAbove (c : ℕ → ℕ → ℂ) : BddAbove (budgetRadii c) := by
  refine ⟨1, ?_⟩
  intro x hx
  change x = 0 ∨ (0 < x ∧ x < 1 ∧ HasCofinalRadiusBudget c x) at hx
  rcases hx with rfl | ⟨_, hx, _⟩
  · norm_num
  · exact hx.le

theorem clippedZeroRadii_nonempty (F : ℂ → ℂ) : (clippedZeroRadii F).Nonempty :=
  ⟨1, Or.inl rfl⟩

theorem clippedZeroRadii_bddBelow (F : ℂ → ℂ) : BddBelow (clippedZeroRadii F) := by
  refine ⟨0, ?_⟩
  intro x hx
  change x = 1 ∨ ∃ z : ℂ, z ∈ ball (0 : ℂ) 1 ∧ F z = 0 ∧ x = ‖z‖ at hx
  rcases hx with rfl | ⟨z, _, _, rfl⟩
  · norm_num
  · exact norm_nonneg z

theorem hvrRadius_nonneg (c : ℕ → ℕ → ℂ) : 0 ≤ hvrRadius c :=
  le_csSup (budgetRadii_bddAbove c) (Or.inl rfl)

theorem hvrRadius_le_one (c : ℕ → ℕ → ℂ) : hvrRadius c ≤ 1 := by
  apply csSup_le (budgetRadii_nonempty c)
  intro x hx
  exact (show 1 ∈ upperBounds (budgetRadii c) from by
    intro y hy
    change y = 0 ∨ (0 < y ∧ y < 1 ∧ HasCofinalRadiusBudget c y) at hy
    rcases hy with rfl | ⟨_, hy, _⟩
    · norm_num
    · exact hy.le) hx

theorem cayleyZeroRadius_nonneg (F : ℂ → ℂ) : 0 ≤ cayleyZeroRadius F := by
  apply le_csInf (clippedZeroRadii_nonempty F)
  intro x hx
  change x = 1 ∨ ∃ z : ℂ, z ∈ ball (0 : ℂ) 1 ∧ F z = 0 ∧ x = ‖z‖ at hx
  rcases hx with rfl | ⟨z, _, _, rfl⟩
  · norm_num
  · exact norm_nonneg z

theorem cayleyZeroRadius_le_one (F : ℂ → ℂ) : cayleyZeroRadius F ≤ 1 :=
  csInf_le (clippedZeroRadii_bddBelow F) (Or.inl rfl)

/-- The supremum of admissible arithmetic/HVR radii is exactly the
infimum of genuine Cayley zero moduli, clipped at one. -/
theorem HVR_RADIUS_EQ_CLIPPED_CAYLEY_ZERO_RADIUS
    (F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (hF : AnalyticOnNhd ℂ F (ball 0 1)) (h0 : F 0 ≠ 0)
    (D : ℝ) (hD : 0 ≤ D)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k))) :
    hvrRadius c = cayleyZeroRadius F := by
  apply le_antisymm
  · apply csSup_le (budgetRadii_nonempty c)
    intro r hr
    change r = 0 ∨ (0 < r ∧ r < 1 ∧ HasCofinalRadiusBudget c r) at hr
    rcases hr with rfl | ⟨hr, hr1, M, hM, hb⟩
    · exact cayleyZeroRadius_nonneg F
    · apply le_csInf (clippedZeroRadii_nonempty F)
      intro x hx
      change x = 1 ∨ ∃ z : ℂ, z ∈ ball (0 : ℂ) 1 ∧ F z = 0 ∧ x = ‖z‖ at hx
      rcases hx with rfl | ⟨z, _, hz, rfl⟩
      · exact hr1.le
      · by_contra hn
        have hmem : z ∈ ball (0 : ℂ) r := by
          rw [mem_ball, dist_zero_right]
          exact lt_of_not_ge hn
        exact (DISK_ZERO_EXCLUSION_OF_COFINAL_HVR_PAIRS F c d r M D
          hr hr1.le hM hD hF h0 htail hm hb z hmem) hz
  · by_contra hn
    have hlt : hvrRadius c < cayleyZeroRadius F := lt_of_not_ge hn
    let r : ℝ := (hvrRadius c + cayleyZeroRadius F) / 2
    let R : ℝ := (r + cayleyZeroRadius F) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [hvrRadius_nonneg c]
    have hrSup : hvrRadius c < r := by dsimp [r]; linarith
    have hrZero : r < cayleyZeroRadius F := by dsimp [r]; linarith
    have hrR : r < R := by dsimp [R]; linarith
    have hRzero : R < cayleyZeroRadius F := by dsimp [R]; linarith
    have hR1 : R ≤ 1 := hRzero.le.trans (cayleyZeroRadius_le_one F)
    have hfree : ∀ z ∈ ball (0 : ℂ) R, F z ≠ 0 := by
      intro z hz hzero
      have hz1 := ball_subset_ball hR1 hz
      have hmem : ‖z‖ ∈ clippedZeroRadii F := Or.inr ⟨z, hz1, hzero, rfl⟩
      have hle : cayleyZeroRadius F ≤ ‖z‖ :=
        csInf_le (clippedZeroRadii_bddBelow F) hmem
      have hzR : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
      linarith
    have hb := COFINAL_BUDGET_OF_ZERO_FREE_LARGER_DISK
      F c d r R hr0 hrR hR1 hF hfree D hD htail hm
    have hmem : r ∈ budgetRadii c := Or.inr ⟨hr0, hrR.trans_le hR1, hb⟩
    have hle : r ≤ hvrRadius c := le_csSup (budgetRadii_bddAbove c) hmem
    exact (not_lt_of_ge hle) hrSup

theorem HVR_RADIUS_ONE_IFF_CAYLEY_DISK_ZERO_FREE
    (F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (hF : AnalyticOnNhd ℂ F (ball 0 1)) (h0 : F 0 ≠ 0)
    (D : ℝ) (hD : 0 ≤ D)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k))) :
    hvrRadius c = 1 ↔ ∀ z ∈ ball (0 : ℂ) 1, F z ≠ 0 := by
  rw [HVR_RADIUS_EQ_CLIPPED_CAYLEY_ZERO_RADIUS F c d hF h0 D hD htail hm]
  constructor
  · intro h z hz hzero
    have hle : cayleyZeroRadius F ≤ ‖z‖ :=
      csInf_le (clippedZeroRadii_bddBelow F) (Or.inr ⟨z, hz, hzero, rfl⟩)
    have hz1 : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz
    linarith
  · intro h
    apply le_antisymm (cayleyZeroRadius_le_one F)
    apply le_csInf (clippedZeroRadii_nonempty F)
    intro x hx
    change x = 1 ∨ ∃ z : ℂ, z ∈ ball (0 : ℂ) 1 ∧ F z = 0 ∧ x = ‖z‖ at hx
    rcases hx with rfl | ⟨z, hz, hzero, _⟩
    · exact le_rfl
    · exact (h z hz hzero).elim

/-- A fixed interior zero defeats every finite mass budget beyond every
moment cutoff. Each chosen negative determinant then persists along
all sufficiently late matching samples. -/
theorem DISK_ZERO_FORCES_ARBITRARILY_LATE_NEGATIVE_DETERMINANTS
    (F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ) (r M D : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hF : AnalyticOnNhd ℂ F (ball 0 1)) (h0 : F 0 ≠ 0)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k)))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) (hzero : F z = 0)
    (K : ℕ) :
    ∃ k : ℕ, K < k ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      pairDeterminant M (radiusWeight r (c n) k) < 0 := by
  classical
  have hlarge : ∃ k : ℕ, K < k ∧ M < ‖radiusWeight r d k‖ := by
    by_contra hn
    let S : ℝ := ∑ k ∈ Finset.range (K + 1), ‖radiusWeight r d k‖
    have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hbound : ∀ k : ℕ, 0 < k → ‖radiusWeight r d k‖ ≤ M + S := by
      intro k _
      by_cases hk : k ≤ K
      · have hk' : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
        have hle : ‖radiusWeight r d k‖ ≤ S :=
          Finset.single_le_sum (fun j _ => norm_nonneg (radiusWeight r d j)) hk'
        linarith
      · have hle : ‖radiusWeight r d k‖ ≤ M :=
          le_of_not_gt (fun h => hn ⟨k, lt_of_not_ge hk, h⟩)
        linarith
    exact (DISK_ZERO_EXCLUSION_OF_FORCED_PACKET_BOUND F d r (M + S) D
      hr hr1 (add_nonneg hM hS) hD hF h0 htail hbound z hz) hzero
  obtain ⟨k, hk, hv⟩ := hlarge
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((radiusWeight_norm_tendsto c d hm r k).eventually (lt_mem_nhds hv))
  refine ⟨k, hk, N, ?_⟩
  intro n hn
  have hgt : M < ‖radiusWeight r (c n) k‖ := hN n hn
  have hp : 0 < (‖radiusWeight r (c n) k‖ - M) *
      (‖radiusWeight r (c n) k‖ + M) :=
    mul_pos (sub_pos.mpr hgt) (by linarith)
  unfold pairDeterminant
  nlinarith

end MasterPackage.UniversalHVRExactRadius

#print axioms MasterPackage.UniversalHVRExactRadius.ZERO_FREE_DISK_IFF_INTERIOR_COFINAL_BUDGETS
#print axioms MasterPackage.UniversalHVRExactRadius.HVR_RADIUS_EQ_CLIPPED_CAYLEY_ZERO_RADIUS
#print axioms MasterPackage.UniversalHVRExactRadius.HVR_RADIUS_ONE_IFF_CAYLEY_DISK_ZERO_FREE
#print axioms MasterPackage.UniversalHVRExactRadius.DISK_ZERO_FORCES_ARBITRARILY_LATE_NEGATIVE_DETERMINANTS
