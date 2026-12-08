import LanglandsAssembly.GrandRHTaylorObstruction
import LanglandsAssembly.AHVRPNTCayleyTaylorGrowth
import LanglandsAssembly.UniversalGrandRHBridge

set_option autoImplicit false
noncomputable section

open Filter Set Metric
open scoped BigOperators Topology NNReal

namespace MasterPackage.UniversalForcedHVRPairBudget

open LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.GrandRHAxiomTransport
open LanglandsAssembly.GrandRHTaylorObstruction
open LanglandsAssembly.GrandRHCayleyGeometry

/-!
# Cofinal HVR pair budgets for the forced prime-Laguerre packet

Source-only candidate. The diagonal mass is free, and positive-order
coefficients are complex. Only finite two-point tests are required on
arbitrarily late matching source samples. An interior zero gives a
persistent negative two-by-two determinant for every fixed mass budget.

The literal finite prime-Laguerre matching rib is separate from the
arithmetic supply of matched coefficients and the uniform pair budget.
No actual automorphic-to-Artin comparison is asserted.
-/

/-- Literal finite prime-Laguerre packet, with the pole Taylor readout
kept separate from the arithmetic coefficients. -/
def forcedLaguerrePacket (a pole : ℕ → ℂ) (k : ℕ) : ℂ :=
  pole k - 5 * ∑ n ∈ Finset.Icc 2 (primeCutoff k),
    a n / (n : ℂ) ^ 3 * (laguerreOne k (5 * Real.log (n : ℝ)) : ℂ)

theorem REGISTERED_FORCED_LAGUERRE_PACKET
    (A : AutomorphicData) (D : A.Datum) (k : ℕ) :
    forcedLaguerrePacket (A.vonMangoldt D) (poleTaylorCoefficient A D) k =
      finitePrimeLaguerre A D k := rfl

/-- Fixed-cutoff matching is a finite linear operation, including the
pole-factor contribution. -/
theorem FORCED_LAGUERRE_MATCH_OF_COEFFICIENT_MATCHING
    (a p : ℕ → ℕ → ℂ) (d q : ℕ → ℂ)
    (ha : ∀ j, Tendsto (fun n => a n j) atTop (𝓝 (d j)))
    (hp : ∀ k, Tendsto (fun n => p n k) atTop (𝓝 (q k)))
    (k : ℕ) :
    Tendsto (fun n => forcedLaguerrePacket (a n) (p n) k)
      atTop (𝓝 (forcedLaguerrePacket d q k)) := by
  unfold forcedLaguerrePacket
  exact (hp k).sub (tendsto_const_nhds.mul
    (tendsto_finset_sum (Finset.Icc 2 (primeCutoff k))
      (fun j _ => ((ha j).div_const ((j : ℂ) ^ 3)).mul
        tendsto_const_nhds)))

def radiusWeight (r : ℝ) (c : ℕ → ℂ) (k : ℕ) : ℂ :=
  c k * (r : ℂ) ^ k

theorem norm_radiusWeight (r : ℝ) (hr : 0 ≤ r) (c : ℕ → ℂ) (k : ℕ) :
    ‖radiusWeight r c k‖ = ‖c k‖ * r ^ k := by
  simp only [radiusWeight, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]

/-- Determinant of the Hermitian pair with common diagonal mass M. -/
def pairDeterminant (M : ℝ) (v : ℂ) : ℝ := M ^ 2 - ‖v‖ ^ 2

theorem PAIR_POSITIVE_IFF_DETERMINANT_NONNEG
    (M : ℝ) (v : ℂ) (hM : 0 ≤ M) :
    PairPositive M v ↔ 0 ≤ pairDeterminant M v := by
  constructor
  · intro h
    have hn := norm_le_of_pairPositive hM h
    unfold pairDeterminant
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  · intro h
    apply pairPositive_of_norm_le hM
    unfold pairDeterminant at h
    by_contra hn
    have hlt : M < ‖v‖ := lt_of_not_ge hn
    have hp : 0 < (‖v‖ - M) * (‖v‖ + M) :=
      mul_pos (sub_pos.mpr hlt) (by linarith)
    nlinarith

/-- For each finite index window and each lower source-index threshold,
one common late source sample passes the whole window. -/
def CofinalPairBudgetAt (c : ℕ → ℕ → ℂ) (r M : ℝ) : Prop :=
  ∀ K N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, k ≤ K → 0 < k → PairPositive M (radiusWeight r (c n) k)

theorem radiusWeight_norm_tendsto
    (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (hmatch : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k)))
    (r : ℝ) (k : ℕ) :
    Tendsto (fun n => ‖radiusWeight r (c n) k‖) atTop
      (𝓝 ‖radiusWeight r d k‖) := by
  unfold radiusWeight
  exact ((hmatch k).mul tendsto_const_nhds).norm

/-- Fixed-index convergence and cofinal finite positive pairs give the
exact target coefficient bound at the same radius and mass. -/
theorem TARGET_RADIUS_BOUND_OF_COFINAL_PAIRS
    (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ) (r M : ℝ)
    (hM : 0 ≤ M)
    (hmatch : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k)))
    (hbudget : CofinalPairBudgetAt c r M) :
    ∀ k : ℕ, 0 < k → ‖radiusWeight r d k‖ ≤ M := by
  intro k hk
  by_contra hn
  have he := (radiusWeight_norm_tendsto c d hmatch r k).eventually
    (lt_mem_nhds (lt_of_not_ge hn))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  obtain ⟨n, hnN, hp⟩ := hbudget k N
  exact (not_lt_of_ge (norm_le_of_pairPositive hM
    (hp k le_rfl hk))) (hN n hnN)

/-- Conversely, any exact target bound gives simultaneous late finite
source positivity with arbitrary strictly positive diagonal slack. -/
theorem COFINAL_PAIRS_OF_TARGET_BOUND_WITH_SLACK
    (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ) (r M ε : ℝ)
    (hM : 0 ≤ M) (hε : 0 < ε)
    (hmatch : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k)))
    (hbound : ∀ k : ℕ, 0 < k → ‖radiusWeight r d k‖ ≤ M) :
    CofinalPairBudgetAt c r (M + ε) := by
  have he : ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ K →
      0 < k → ‖radiusWeight r (c n) k‖ ≤ M + ε := by
    intro K
    induction K with
    | zero =>
      exact Eventually.of_forall (fun n k hk hp => by omega)
    | succ K ih =>
      have hlast := (radiusWeight_norm_tendsto c d hmatch r (K + 1)).eventually
        (gt_mem_nhds (show ‖radiusWeight r d (K + 1)‖ < M + ε from
          lt_of_le_of_lt (hbound (K + 1) (Nat.succ_pos K)) (by linarith)))
      filter_upwards [ih, hlast] with n hn hlastn
      intro k hk hkp
      by_cases h : k ≤ K
      · exact hn k h hkp
      · have hk' : k = K + 1 := by omega
        subst k
        exact le_of_lt hlastn
  intro K N
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (he K)
  refine ⟨max N J, le_max_left _ _, ?_⟩
  intro k hk hkp
  exact pairPositive_of_norm_le (by linarith)
    (hJ (max N J) (le_max_right _ _) k hk hkp)

/-- A bounded arithmetic truncation error and a positive-order weighted
packet bound control the actual logarithmic Taylor sequence. -/
theorem LOG_TAYLOR_RADIUS_BOUND_OF_FORCED_PACKET
    (F : ℂ → ℂ) (d : ℕ → ℂ) (r M D : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hbound : ∀ k : ℕ, 0 < k → ‖radiusWeight r d k‖ ≤ M) :
    ∀ k : ℕ, ‖logarithmicTaylor F k‖ * r ^ k ≤
      M + D + ‖logarithmicTaylor F 0‖ := by
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, mul_one]
    linarith
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hw := hbound k hkpos
  rw [norm_radiusWeight r hr d k] at hw
  have hrpow : 0 ≤ r ^ k := pow_nonneg hr _
  have hrpow1 : r ^ k ≤ 1 := pow_le_one₀ hr hr1
  have ht := norm_le_norm_sub_add (logarithmicTaylor F k) (d k)
  calc
    _ ≤ (‖logarithmicTaylor F k - d k‖ + ‖d k‖) * r ^ k :=
      mul_le_mul_of_nonneg_right ht hrpow
    _ = ‖logarithmicTaylor F k - d k‖ * r ^ k + ‖d k‖ * r ^ k :=
      by ring
    _ ≤ D * r ^ k + M :=
      add_le_add (mul_le_mul_of_nonneg_right (htail k) hrpow) hw
    _ ≤ D * 1 + M := add_le_add_right
      (mul_le_mul_of_nonneg_left hrpow1 hD) M
    _ ≤ _ := by linarith [norm_nonneg (logarithmicTaylor F 0)]

/-- Direct radius-specific zero exclusion using the already registered
analytic-order and Taylor-radius receiver. -/
theorem DISK_ZERO_EXCLUSION_OF_FORCED_PACKET_BOUND
    (F : ℂ → ℂ) (d : ℕ → ℂ) (r M D : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hF : AnalyticOnNhd ℂ F (ball 0 1)) (h0 : F 0 ≠ 0)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hbound : ∀ k : ℕ, 0 < k → ‖radiusWeight r d k‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 := by
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hR : 0 < R := by
    exact_mod_cast (show 0 < (R : ℝ) from hr)
  have hR1 : R ≤ 1 := by
    exact_mod_cast (show (R : ℝ) ≤ 1 from hr1)
  exact zeroFree_of_logarithmicCoefficientBound F R
    (M + D + ‖logarithmicTaylor F 0‖) hR hR1 hF h0
    (LOG_TAYLOR_RADIUS_BOUND_OF_FORCED_PACKET F d r M D
      hr.le hr1 hM hD htail hbound)

theorem DISK_ZERO_EXCLUSION_OF_COFINAL_HVR_PAIRS
    (F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ) (r M D : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hF : AnalyticOnNhd ℂ F (ball 0 1)) (h0 : F 0 ≠ 0)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hmatch : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k)))
    (hbudget : CofinalPairBudgetAt c r M) :
    ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 :=
  DISK_ZERO_EXCLUSION_OF_FORCED_PACKET_BOUND F d r M D hr hr1 hM hD
    hF h0 htail (TARGET_RADIUS_BOUND_OF_COFINAL_PAIRS c d r M
      hM hmatch hbudget)

/-- A genuine disk zero produces one fixed index where every sufficiently
late matching source sample violates the same two-point determinant.
The index can depend on the zero, radius, and proposed finite mass. -/
theorem DISK_ZERO_FORCES_PERSISTENT_NEGATIVE_HVR_DETERMINANT
    (F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ) (r M D : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hF : AnalyticOnNhd ℂ F (ball 0 1)) (h0 : F 0 ≠ 0)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hmatch : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k)))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) (hzero : F z = 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      pairDeterminant M (radiusWeight r (c n) k) < 0 := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ M < ‖radiusWeight r d k‖ := by
    by_contra hn
    have hb : ∀ k : ℕ, 0 < k → ‖radiusWeight r d k‖ ≤ M := by
      intro k hk
      exact le_of_not_gt (fun h => hn ⟨k, hk, h⟩)
    exact (DISK_ZERO_EXCLUSION_OF_FORCED_PACKET_BOUND F d r M D
      hr hr1 hM hD hF h0 htail hb z hz) hzero
  obtain ⟨k, hk, hv⟩ := hex
  have he := (radiusWeight_norm_tendsto c d hmatch r k).eventually
    (lt_mem_nhds hv)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨k, hk, N, ?_⟩
  intro n hn
  have hgt := hN n hn
  change M < ‖radiusWeight r (c n) k‖ at hgt
  have hp : 0 < (‖radiusWeight r (c n) k‖ - M) *
      (‖radiusWeight r (c n) k‖ + M) :=
    mul_pos (sub_pos.mpr hgt) (by linarith)
  unfold pairDeterminant
  nlinarith

/-- Specialization to the project's literal arithmetic sequence; only
the existing prime-tail comparison and analytic geometry are consumed. -/
theorem REGISTERED_LAGUERRE_DISK_EXCLUSION_OF_HVR_PAIRS
    (A : AutomorphicData) (D : A.Datum) (H : CayleyAnalyticData A)
    (tail : ExponentialTail A) (c : ℕ → ℕ → ℂ) (r M : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hM : 0 ≤ M)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop
      (𝓝 (finitePrimeLaguerre A D k)))
    (hb : CofinalPairBudgetAt c r M) :
    ∀ z ∈ ball (0 : ℂ) r, cayleyRegularized A D z ≠ 0 := by
  obtain ⟨B, hB, htail⟩ := boundedDifference_of_exponentialTail A tail D
  exact DISK_ZERO_EXCLUSION_OF_COFINAL_HVR_PAIRS
    (cayleyRegularized A D) c (finitePrimeLaguerre A D) r M B
    hr hr1 hM hB (H.analytic D) (H.centerNonzero D)
    (fun k => by simpa only [logarithmicTaylor_eq_registered] using htail k)
    hm hb

def universalPullback (U : UniversalCompletedLFamily)
    (completion : U.Object → ℂ → ℂ) (L : U.Object) (w : ℂ) : ℂ :=
  completion L (primeCayley w)

/-- Exact completed-family readout and arithmetic providers. The mass
budget is chosen for each object and radius before the finite windows. -/
structure UniversalForcedHVRPackets (U : UniversalCompletedLFamily) where
  completion : U.Object → ℂ → ℂ
  entire : ∀ L, Differentiable ℂ (completion L)
  anchor : ∀ L, completion L 3 ≠ 0
  zero_readout : ∀ L z, U.nontrivialZero L z → completion L z = 0
  forced : U.Object → ℕ → ℂ
  source : U.Object → ℕ → ℕ → ℂ
  matching : ∀ L k, Tendsto (fun n => source L n k) atTop
    (𝓝 (forced L k))
  tail : ∀ L, BoundedDifference
    (logarithmicTaylor (universalPullback U completion L)) (forced L)
  budgets : ∀ L r, 0 < r → r < 1 → ∃ M : ℝ, 0 ≤ M ∧
    CofinalPairBudgetAt (source L) r M
  reflection : ∀ L z, U.nontrivialZero L z →
    ∃ M : U.Object, ∃ w : ℂ, U.nontrivialZero M w ∧ w.re = 1 - z.re

theorem UNIVERSAL_RH_OF_COFINAL_FORCED_HVR_PAIRS
    (U : UniversalCompletedLFamily) (B : UniversalForcedHVRPackets U) :
    UNIVERSAL_RH_PLUS U := by
  have hR : ∀ L z, U.nontrivialZero L z → z.re ≤ (1 : ℝ) / 2 := by
    intro L z hz
    by_contra hn
    have hright : (1 : ℝ) / 2 < z.re := lt_of_not_ge hn
    let w := inversePrimeCayley z
    have hw : ‖w‖ < 1 := inversePrimeCayley_norm_lt_one z hright
    let r : ℝ := (1 + ‖w‖) / 2
    have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hwr : w ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right]
      dsimp [r]
      linarith
    let F := universalPullback U B.completion L
    have hF : AnalyticOnNhd ℂ F (ball 0 1) := by
      intro v hv
      have hv' : ‖v‖ < 1 := by simpa [mem_ball, dist_zero_right] using hv
      exact ((B.entire L).analyticAt (primeCayley v)).comp
        (LanglandsAssembly.AHVRPNTCayleyTaylorGrowth.primeCayley_analyticAt hv')
    have h0 : F 0 ≠ 0 := by
      simpa [F, universalPullback, primeCayley] using B.anchor L
    have hzero : F w = 0 := by
      dsimp [F, universalPullback, w]
      rw [primeCayley_inverse z hright]
      exact B.zero_readout L z hz
    obtain ⟨D, hD, htail⟩ := B.tail L
    obtain ⟨M, hM, hb⟩ := B.budgets L r hr hr1
    exact (DISK_ZERO_EXCLUSION_OF_COFINAL_HVR_PAIRS F
      (B.source L) (B.forced L) r M D hr hr1.le hM hD hF h0
      htail (B.matching L) hb w hwr) hzero
  intro L z hz
  have hle := hR L z hz
  obtain ⟨M, w, hw, he⟩ := B.reflection L z hz
  have hwle := hR M w hw
  linarith

end MasterPackage.UniversalForcedHVRPairBudget

#print axioms MasterPackage.UniversalForcedHVRPairBudget.FORCED_LAGUERRE_MATCH_OF_COEFFICIENT_MATCHING
#print axioms MasterPackage.UniversalForcedHVRPairBudget.PAIR_POSITIVE_IFF_DETERMINANT_NONNEG
#print axioms MasterPackage.UniversalForcedHVRPairBudget.TARGET_RADIUS_BOUND_OF_COFINAL_PAIRS
#print axioms MasterPackage.UniversalForcedHVRPairBudget.DISK_ZERO_FORCES_PERSISTENT_NEGATIVE_HVR_DETERMINANT
#print axioms MasterPackage.UniversalForcedHVRPairBudget.REGISTERED_LAGUERRE_DISK_EXCLUSION_OF_HVR_PAIRS
#print axioms MasterPackage.UniversalForcedHVRPairBudget.UNIVERSAL_RH_OF_COFINAL_FORCED_HVR_PAIRS
