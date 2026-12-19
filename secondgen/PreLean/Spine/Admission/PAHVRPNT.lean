import PreLean.Spine.Admission.PAHVRSampling
import PreLean.Spine.Admission.PAHVRInverse
import PreLean.Spine.Admission.PAHVRAsymptotic
import PreLean.Spine.Admission.PAHVRRelation
import PreLean.Spine.Admission.PAHVRCutoff
import PreLean.Spine.Admission.PAHVRPowerMoments
import PreLean.Spine.Admission.PAHVRSubexponential
import PreLean.Spine.Admission.PAHVREnvelope
import PreLean.Spine.Admission.PAHVRBinomialTest
import PreLean.Spine.Admission.PAHVRBR
import PreLean.Spine.Admission.PAHVRBRTransition
import PreLean.Spine.Admission.PAHVRBRLocalRank
import PreLean.Spine.Admission.PAHVRBRDiagonalTest
import PreLean.Spine.Admission.PAHVRBRReturn
import PreLean.Spine.Admission.PAHVRBRSummable
import PreLean.Spine.Admission.PAHVRBRAsymptotics
import PreLean.Spine.Admission.PAHVRBRExamples
import PreLean.Spine.Admission.PAHVRBRFixed
import PreLean.Spine.Admission.PAHVRBRGrowing
import PreLean.Spine.Admission.PAHVRBRDecode
import PreLean.Spine.Admission.PAHVRBRTransfer

/-!
# Subexponential growth and exact recovery of the P-functional

The open target is AHVRSubexponentialCriterion. For every polynomial
relation, the logarithm of one plus the normalized response should be
o(r). The equivalence below uses the leading prime power to rule out
intermediate growth for this particular response family. Equivalently,
one can bound the single sequence ahvrScalarGrowth over all polynomials.
The binomial transform removes the support-dependent scale. The equivalent
AHVRFiniteInequality uses explicit cutoffs and quantifies over all rational
polynomials without asking whether they vanish at the exact jets.

One can select as many even shifts as there are coordinates, arbitrarily
far out. For all sufficiently large windows the truncated measurements
remain invertible. Recalibrating at the chosen width yields exact recovery
and a uniform bound on the propagation of measurement error.
-/
noncomputable section

namespace Secondgen.Admission
open Filter Secondgen.Foundations
open scoped Topology

/-- A sufficient small-tail condition for using the same shifts at finite width. -/
theorem exists_ahvr_window_basis (I : Finset Index) (B : ℕ) :
    ∃ q : I → ℕ, Function.Injective q ∧ (∀ r, B < q r) ∧
      ∃ K : ℝ, 0 < K ∧ (∀ v, ‖v‖ ≤ K * ‖ahvrFullMap q v‖) ∧
        ∀ R : ℕ, K * (ahvrSamplingBound q * ahvrReferenceTail R) ≤ 1 / 2 →
          ∃ D : (I → ℂ) ≃ₗ[ℂ] (I → ℂ),
            (∀ v, D (ahvrWindowMap q R v) = v) ∧ ∀ y, ‖D y‖ ≤ (2 * K) * ‖y‖ := by
  obtain ⟨q, hq, hB, E, hE⟩ := exists_ahvr_full_basis I B
  obtain ⟨K, hK, hb, hpert⟩ := exists_stable_inverse E
  refine ⟨q, hq, hB, K, hK, fun v => by rw [← hE]; exact hb v, ?_⟩
  intro R hR
  apply hpert (ahvrWindowMap q R)
  intro v
  rw [hE]
  refine (mul_le_mul_of_nonneg_left (ahvr_sampling_error q R v) hK.le).trans ?_
  rw [← mul_assoc K]
  exact mul_le_mul_of_nonneg_right hR (norm_nonneg v)

/-- The entries are the actual corrected compact zero statistics. -/
def ahvrSamples {I : Finset Index} (q : I → ℕ) (R : ℕ) (p : Poly) (r : I) : ℂ :=
  ahvrWindowResponse I p (ahvrSampleShift (q r)) (ahvrSampleShift_nonneg _) R

theorem ahvrSamples_eq {I : Finset Index} (q : I → ℕ) (R : ℕ) (p : Poly) :
    ahvrSamples q R p = ahvrWindowMap q R (ahvrGradient I p) := by
  funext r
  exact (ahvrWindowMap_gradient q p R r).symm

/-- Apply the inverse sampling matrix, then evaluate the coordinate transforms. -/
def ahvrRecover {I : Finset Index} (D : (I → ℂ) ≃ₗ[ℂ] (I → ℂ))
    (z : ℂ) (y : I → ℂ) : ℂ :=
  ∑ i : I, D y i * pTransformJet z i

/-- Exactly one sample per coordinate, with the shifts chosen beyond any
given bound. The same constant works for every sufficiently large window,
every polynomial and every point on the closed subdisk. -/
theorem exists_pTransform_finite_window (I : Finset Index) (B : ℕ) :
    ∃ q : I → ℕ, Function.Injective q ∧ (∀ r, B < q r) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ R : ℕ in atTop, ∃ D : (I → ℂ) ≃ₗ[ℂ] (I → ℂ),
          ∀ p : Poly, D (ahvrSamples q R p) = ahvrGradient I p ∧
            ∀ z : ℂ, ‖z‖ ≤ ρ →
              ahvrRecover D z (ahvrSamples q R p) = A6.atomicTransform (pAtoms I p) z ∧
              ∀ y : I → ℂ, ‖ahvrRecover D z y - A6.atomicTransform (pAtoms I p) z‖ ≤
                C * ‖y - ahvrSamples q R p‖ := by
  obtain ⟨q, hq, hB, K, hK, _, hR⟩ := exists_ahvr_window_basis I B
  refine ⟨q, hq, hB, ?_⟩
  intro ρ hρ hr
  obtain ⟨L, hL, hpair⟩ := exists_pTransform_bound I ρ hρ hr
  refine ⟨L * (2 * K), mul_nonneg hL (by positivity), ?_⟩
  have ht : Tendsto (fun R => K * (ahvrSamplingBound q * ahvrReferenceTail R))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ahvrReferenceTail_tendsto.const_mul (ahvrSamplingBound q)).const_mul K
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with R hsmall
  obtain ⟨D, hD, hbound⟩ := hR R (le_of_lt hsmall)
  refine ⟨D, fun p => ?_⟩
  have hg : D (ahvrSamples q R p) = ahvrGradient I p := by rw [ahvrSamples_eq, hD]
  refine ⟨hg, fun z hz => ?_⟩
  have he : ahvrRecover D z (ahvrSamples q R p) = A6.atomicTransform (pAtoms I p) z := by
    rw [ahvrRecover, hg, pTransform_eq_pairing I p z (hz.trans_lt hr)]
    exact I.sum_attach (fun i => gradient p i * pTransformJet z i)
  refine ⟨he, fun y => ?_⟩
  rw [← he, ahvrRecover, ahvrRecover, ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  have h := hpair z hz (D (y - ahvrSamples q R p))
  rw [map_sub] at h
  refine h.trans ?_
  rw [← map_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound _) hL

open AHVR.PrimeReconstruction

/-- Replace the compact zero statistic by AHVRPNT's prime-power moment
statistic at width X. The spectral support radius R stays fixed. -/
def ahvrPrimeSamples {I : Finset Index} (q : I → ℕ) (R : ℕ) (p : Poly)
    (X : ℕ) (r : I) : ℂ :=
  PFunctional I p (ahvrCorrectionJet (ahvrSampleShift (q r))) -
    PFunctional I p (fun i => (weightedStatistic (fun t =>
      (primeMomentResponse (1 : DirichletCharacter ℂ 1) (width X) t).re)
      (ahvrZeroTest (ahvrSampleShift (q r)) (ahvrSampleShift_nonneg _) R i) : ℂ))

theorem ahvrPrimeSamples_limit {I : Finset Index} (q : I → ℕ) (R : ℕ) (p : Poly) :
    Tendsto (ahvrPrimeSamples q R p) atTop (𝓝 (ahvrSamples q R p)) := by
  apply tendsto_pi_nhds.mpr
  intro r
  exact tendsto_const_nhds.sub (ahvr_zero_statistic_limit I p
    (ahvrZeroTest (ahvrSampleShift (q r)) (ahvrSampleShift_nonneg _) R))

/-- At any sufficiently large fixed R, the prime-power moment statistics
recover the original transform uniformly on closed subdisks as X grows. -/
theorem exists_pTransform_prime_limit (I : Finset Index) (B : ℕ) :
    ∃ q : I → ℕ, Function.Injective q ∧ (∀ r, B < q r) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∀ᶠ R : ℕ in atTop,
        ∃ D : (I → ℂ) ≃ₗ[ℂ] (I → ℂ), ∀ p : Poly,
          D (ahvrSamples q R p) = ahvrGradient I p ∧
          TendstoUniformlyOn (fun X z => ahvrRecover D z (ahvrPrimeSamples q R p X))
            (A6.atomicTransform (pAtoms I p)) atTop {z : ℂ | ‖z‖ ≤ ρ} := by
  obtain ⟨q, hq, hB, h⟩ := exists_pTransform_finite_window I B
  refine ⟨q, hq, hB, ?_⟩
  intro ρ hρ hr
  obtain ⟨C, _, hc⟩ := h ρ hρ hr
  filter_upwards [hc] with R hR
  obtain ⟨D, hD⟩ := hR
  refine ⟨D, fun p => ⟨(hD p).1, ?_⟩⟩
  have ht : Tendsto (fun X => C * ‖ahvrPrimeSamples q R p X - ahvrSamples q R p‖)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (((ahvrPrimeSamples_limit q R p).sub
        (tendsto_const_nhds (x := ahvrSamples q R p))).norm.const_mul C)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with X hX
  intro z hz
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (((hD p).2 z hz).2 _) hX

/-- The same shifts work on both finite sides. D inverts the arithmetic
cutoff and T sends its samples to the actual corrected compact zero tests.
The two thresholds work independently of the polynomial. -/
theorem exists_ahvr_finite_transfer (I : Finset Index) (B : ℕ) :
    ∃ q : I → ℕ, Function.Injective q ∧ (∀ r, B < q r) ∧
      ∃ K : ℝ, 0 < K ∧ ∃ N₀ R₀ : ℕ, ∀ N ≥ N₀,
        ∃ D : (I → ℂ) ≃ₗ[ℂ] (I → ℂ),
          (∀ y, ‖D y‖ ≤ 2 * K * ‖y‖) ∧
          (∀ p : Poly, D (ahvrCutoffSamples q N p) = ahvrGradient I p ∧
            ∀ z : ℂ, ‖z‖ < 1 → ahvrRecover D z (ahvrCutoffSamples q N p) =
              A6.atomicTransform (pAtoms I p) z) ∧
          ∀ R ≥ R₀, ∃ T : (I → ℂ) ≃ₗ[ℂ] (I → ℂ),
            ∀ p : Poly, T (ahvrCutoffSamples q N p) = ahvrSamples q R p := by
  obtain ⟨q, hq, hB, E, hE⟩ := exists_ahvr_full_basis I B
  obtain ⟨K, hK, _, hpert⟩ := exists_stable_inverse E
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 (ahvrCutoff_close q K hK)
  have ht : Tendsto (fun R => K * (ahvrSamplingBound q * ahvrReferenceTail R))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ahvrReferenceTail_tendsto.const_mul (ahvrSamplingBound q)).const_mul K
  obtain ⟨R₀, hR⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨q, hq, hB, K, hK, N₀, R₀, ?_⟩
  intro N hN'
  obtain ⟨D, hD, hb⟩ := hpert (ahvrCutoffMap q N) (fun v => by rw [hE]; exact hN N hN' v)
  have hgrad (p : Poly) : D (ahvrCutoffSamples q N p) = ahvrGradient I p := by
    rw [ahvrCutoffSamples_eq, hD]
  refine ⟨D, hb, fun p => ⟨hgrad p, ?_⟩, ?_⟩
  · intro z hz
    rw [ahvrRecover, hgrad, pTransform_eq_pairing I p z hz]
    exact I.sum_attach (fun i => gradient p i * pTransformJet z i)
  · intro R hR'
    have hsmall (v : I → ℂ) : K * ‖ahvrWindowMap q R v - E v‖ ≤ 1 / 2 * ‖v‖ := by
      rw [hE]
      refine (mul_le_mul_of_nonneg_left (ahvr_sampling_error q R v) hK.le).trans ?_
      rw [← mul_assoc K]
      exact mul_le_mul_of_nonneg_right (le_of_lt (hR R hR')) (norm_nonneg v)
    obtain ⟨W, hW, _⟩ := hpert (ahvrWindowMap q R) hsmall
    refine ⟨D.trans W.symm, fun p => ?_⟩
    apply W.injective
    rw [LinearEquiv.trans_apply, W.apply_symm_apply, hgrad, ahvrSamples_eq, hW]

private theorem ahvr_threshold_of_atoms {I : Finset Index} (N : ℕ) (p : Poly)
    (hdetect : (∀ n, n < N → mangoldtBeta I p n = 0) → ∀ i ∈ I, gradient p i = 0) :
    (∃ᶠ r in atTop, ‖ahvrResponseSeq I p r‖ ≤ point N ^ r) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  have hpos (n : ℕ) : 0 < point n := by unfold point; positivity
  constructor
  · intro h i hi
    by_contra hne
    obtain ⟨k, _, hmin, hk, ht⟩ := exists_ahvr_leading_prime_power I p ⟨i, hi, hne⟩
    have hlt : k < N := by
      by_contra! hle
      exact hne (hdetect (fun n hn => hmin n (hn.trans_le hle)) i hi)
    have hratio := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (hpos N).le (hpos k).le)
      ((div_lt_one (hpos k)).mpr (point_strictAnti hlt))
    apply h
    filter_upwards [hratio.eventually_lt ht.norm (norm_pos_iff.mpr hk)] with r hr
    rw [div_pow, norm_div, norm_pow, Complex.norm_of_nonneg (hpos k).le] at hr
    exact not_le.mpr ((div_lt_div_iff_of_pos_right (pow_pos (hpos k) r)).mp hr)
  · intro hg
    exact ((ahvr_frequently_zero_iff I p).mpr hg).mono fun r hr => by
      rw [hr, norm_zero]
      exact pow_nonneg (hpos N).le r

/-- Any arithmetic cutoff admitting a left inverse supplies a threshold. -/
theorem ahvr_threshold_of_cutoff {I : Finset Index} (q : I → ℕ) (N : ℕ)
    (D : (I → ℂ) ≃ₗ[ℂ] (I → ℂ))
    (hD : ∀ p : Poly, D (ahvrCutoffSamples q N p) = ahvrGradient I p) (p : Poly) :
    (∃ᶠ r in atTop, ‖ahvrResponseSeq I p r‖ ≤ point N ^ r) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  apply ahvr_threshold_of_atoms
  intro h i hi
  have hy : ahvrCutoffSamples q N p = 0 := by
    funext j
    change (∑ n ∈ Finset.range N, mangoldtBeta I p n * (point n : ℂ) ^ q j) = 0
    apply Finset.sum_eq_zero
    intro n hn
    rw [h n (Finset.mem_range.mp hn), zero_mul]
  have hg := hD p
  rw [hy, map_zero] at hg
  exact congrFun hg.symm ⟨i, hi⟩

/-- This threshold depends explicitly on the completed coordinate set alone.
No numerical inversion or choice of spectral sample positions is required. -/
theorem ahvr_explicit_threshold (I : Finset Index) (p : Poly) :
    (∃ᶠ r in atTop, ‖ahvrResponseSeq I p r‖ ≤ point (2 ^ (jetClosure I).card) ^ r) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  apply ahvr_threshold_of_atoms
  intro h i hi
  by_contra hne
  obtain ⟨j, hj, hn⟩ := exists_ahvr_dyadic_atom I p ⟨i, hi, hne⟩
  exact hn (h _ hj)

theorem exists_ahvr_single_threshold (I : Finset Index) :
    ∃ N : ℕ, ∀ p : Poly,
      (∃ᶠ r in atTop, ‖ahvrResponseSeq I p r‖ ≤ point N ^ r) ↔
        ∀ i ∈ I, gradient p i = 0 := by
  exact ⟨2 ^ (jetClosure I).card, ahvr_explicit_threshold I⟩

/-- Exact cancellation on any unbounded set of even shifts for each
relation is equivalent to algebraic independence of the evaluated jets. -/
theorem algebraicIndependent_iff_ahvr_recurrence :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ (I : Finset Index) (p : Poly), FiniteRelation I p →
        ∃ᶠ r in atTop, ahvrResponseSeq I p r = 0 := by
  constructor
  · intro h I p hp
    apply (ahvr_frequently_zero_iff I p).mpr
    rw [relation_zero_of_independent h hp.1]
    intro i _
    simp [gradient]
  · intro h
    by_contra hn
    obtain ⟨I, p, hp, i, hi, hne⟩ := exists_transverse_relation hn
    exact hne ((ahvr_frequently_zero_iff I p).mp (h I p hp) i hi)

/-- An equivalent criterion tolerating scale-dependent errors and subsequences.
This reduction supplies no smallness assumption for numerical relations. -/
theorem algebraicIndependent_iff_ahvr_small_subsequences :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ (I : Finset Index) (p : Poly), FiniteRelation I p →
        ∀ k : ℕ, IsPrimePow (k + 1) → ∀ ε : ℝ, 0 < ε →
          ∃ᶠ r in atTop, ‖ahvrResponseSeq I p r / (point k : ℂ) ^ r‖ < ε := by
  rw [algebraicIndependent_iff_ahvr_recurrence]
  exact forall_congr' fun I => forall_congr' fun p => forall_congr' fun _ =>
    (ahvr_frequently_zero_iff I p).trans (ahvr_small_subsequence_iff I p).symm

/-- A single explicit tolerance sequence, independent of I and p.
The numerical smallness of relation responses remains an open hypothesis. -/
theorem algebraicIndependent_iff_ahvr_diagonal :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ (I : Finset Index) (p : Poly), FiniteRelation I p →
        ∃ᶠ r in atTop, ‖ahvrResponseSeq I p r‖ ≤ point r ^ r := by
  rw [algebraicIndependent_iff_ahvr_recurrence]
  constructor
  · intro h I p hp
    exact (h I p hp).mono fun r hr => by
      rw [hr, norm_zero]
      exact pow_nonneg (point_mem r).1 r
  · intro h I p hp
    obtain ⟨N, hN⟩ := exists_ahvr_single_threshold I
    apply (ahvr_frequently_zero_iff I p).mpr
    apply (hN p).mp
    refine ((eventually_ge_atTop N).and_frequently (h I p hp)).mono ?_
    intro r hr
    exact hr.2.trans (pow_le_pow_left₀ (point_mem r).1 (point_strictAnti.antitone hr.1) r)

/-- One geometric rate per polynomial, with the exponent computed from
the variables actually occurring in it. The smallness condition is open. -/
theorem algebraicIndependent_iff_ahvr_exponential :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ p : Poly, Relation p → ∃ᶠ r in atTop,
        ‖ahvrResponseSeq p.vars p r‖ ≤ point (2 ^ (jetClosure p.vars).card) ^ r := by
  constructor
  · intro h p hp
    apply (ahvr_explicit_threshold p.vars p).mpr
    rw [relation_zero_of_independent h hp]
    intro i _
    simp [gradient]
  · intro h
    by_contra hn
    obtain ⟨p, hp, _, _, ⟨i, hi⟩, hg⟩ := exists_minimal_transverse_relation hn
    exact hg i hi ((ahvr_explicit_threshold p.vars p).mp (h p hp) i hi)

/-- The open arithmetic target. The scale is determined by the variables
of p. The response is the full corrected spectral sample at 2r. -/
def AHVRSubexponentialCriterion : Prop :=
  ∀ p : Poly, Relation p →
    HasSubexponentialGrowth (ahvrNormalizedResponse p.vars p)

/-- This is an equivalence of targets. The required upper bound on the
growth of the normalized responses remains to be established. -/
theorem algebraicIndependent_iff_ahvr_subexponential :
    AlgebraicIndependent ℚ zetaJet ↔ AHVRSubexponentialCriterion := by
  rw [algebraicIndependent_iff_ahvr_exponential]
  unfold AHVRSubexponentialCriterion
  exact forall_congr' fun p => forall_congr' fun _ =>
    (ahvr_explicit_threshold p.vars p).trans (ahvr_subexponential_iff p.vars p).symm

/-- The logarithmic formulation is well-defined even at a zero response. -/
theorem algebraicIndependent_iff_ahvr_log_rate :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ p : Poly, Relation p →
        Tendsto (fun r : ℕ => Real.log (1 + ahvrNormalizedResponse p.vars p r) / (r : ℝ))
          atTop (𝓝 0) := by
  rw [algebraicIndependent_iff_ahvr_subexponential]
  unfold AHVRSubexponentialCriterion
  exact forall_congr' fun p => forall_congr' fun _ =>
    subexponentialGrowth_iff_log (ahvrNormalizedResponse_nonneg p.vars p)

/-- For these sequences, arbitrarily late samples at each positive rate
already suffice. In general such a subsequence bound is weaker. -/
theorem algebraicIndependent_iff_ahvr_sparse_subexponential :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ p : Poly, Relation p → ∀ ε : ℝ, 0 < ε → ∃ᶠ r : ℕ in atTop,
        ahvrNormalizedResponse p.vars p r ≤ Real.exp (ε * (r : ℝ)) := by
  rw [algebraicIndependent_iff_ahvr_subexponential]
  unfold AHVRSubexponentialCriterion
  exact forall_congr' fun p => forall_congr' fun _ =>
    (ahvr_subexponential_iff p.vars p).trans (ahvr_sparse_subexponential_iff p.vars p).symm

/-- The two formulations agree. The scalar sequence avoids quantification
over unknown relations by testing a growing list of nonzero polynomials. -/
theorem ahvr_subexponential_iff_scalar_growth :
    AHVRSubexponentialCriterion ↔ HasSubexponentialGrowth ahvrScalarGrowth :=
  algebraicIndependent_iff_ahvr_subexponential.symm.trans
    algebraicIndependent_iff_ahvr_scalar_growth

theorem algebraicIndependent_iff_ahvr_scalar_log_rate :
    AlgebraicIndependent ℚ zetaJet ↔
      Tendsto (fun n : ℕ => Real.log (ahvrScalarGrowth n) / (n : ℝ)) atTop (𝓝 0) := by
  rw [algebraicIndependent_iff_ahvr_scalar_growth]
  have hpos (n : ℕ) : 0 < ahvrScalarGrowth n := zero_lt_one.trans_le (ahvrScalarGrowth_ge_one n)
  have hcast : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)
  constructor
  · intro hg
    refine squeeze_zero (fun n => div_nonneg
      (Real.log_nonneg (ahvrScalarGrowth_ge_one n)) (Nat.cast_nonneg n)) ?_
      ((subexponentialGrowth_iff_log
        (fun n => (hpos n).le)).mp hg)
    intro n
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (hpos n) (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg n)
  · intro ht ε hε
    filter_upwards [(tendsto_order.mp ht).2 ε hε, hcast] with n hn hnpos
    exact (Real.log_le_iff_le_exp (hpos n)).mp ((div_lt_iff₀ hnpos).mp hn).le

/-- The binomial transform has a common growth criterion for every support. -/
theorem algebraicIndependent_iff_ahvr_binomial :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ p : Poly, Relation p →
        HasSubexponentialGrowth (fun N => ‖ahvrBinomial p.vars p N‖) := by
  rw [algebraicIndependent_iff_ahvr_subexponential]
  unfold AHVRSubexponentialCriterion
  exact forall_congr' fun p => forall_congr' fun _ =>
    (ahvr_subexponential_iff p.vars p).trans (ahvrBinomial_subexponential_iff p.vars p).symm

/-- Approximate jets may be supplied by any sequence with the stated accuracy.
The quantifier over polynomials precedes the choice of arbitrarily late stages. -/
theorem algebraicIndependent_iff_ahvr_binomial_test {X : ℕ → Index → ℂ}
    (hX : ∀ i, Tendsto (fun N : ℕ => (2 : ℝ) ^ N * ‖X N i - zetaJet i‖) atTop (𝓝 0)) :
    AlgebraicIndependent ℚ zetaJet ↔ ∀ p : Poly, ∃ᶠ N in atTop, AHVRBinomialTest X p N := by
  rw [algebraicIndependent_iff_ahvr_binomial]
  exact forall_congr' fun p =>
    (forall_congr' fun _ => ahvrBinomial_subexponential_iff p.vars p).trans
      (ahvrBinomialTest_frequently_iff hX p).symm

/-- The finite inequality is an equivalent open target. At stage N it uses
4^N terms for the jets and the first N integers for the binomial response. -/
theorem algebraicIndependent_iff_ahvr_finite_inequality :
    AlgebraicIndependent ℚ zetaJet ↔ AHVRFiniteInequality :=
  algebraicIndependent_iff_ahvr_binomial_test ahvrExplicitInput_accuracy

/-- Conditional Ball–Rivoal specialization. A common new value works for
all the bounded-degree offsets, and each resulting inequality holds eventually. -/
theorem CX_BR.cofinal_finite_inequality (h : CX_BR) (I : Finset Index) (d K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ (∀ i ∈ I, i.1 < k) ∧ Irrational (zetaJet (k, 0)).re ∧
      ∀ a : ℚ, a ≠ 0 → ∀ q : Poly, q.vars ⊆ I → q.totalDegree ≤ d →
        ∀ᶠ N in atTop, AHVRBinomialTest ahvrExplicitInput (brExtension k a q) N :=
  h.cofinal_binomial_test I d K ahvrExplicitInput_accuracy

/-- In the value-only affine case the witness precedes both rational coefficients. -/
theorem CX_BR.cofinal_affine_test (h : CX_BR) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ Irrational (zetaJet (k, 0)).re ∧
      ∀ a : ℚ, a ≠ 0 → ∀ b : ℚ, ∀ᶠ N in atTop,
        AHVRBinomialTest ahvrExplicitInput (brExtension k a (MvPolynomial.C b)) N := by
  obtain ⟨k, hk, _, hirr, hall⟩ := h.cofinal_finite_inequality ∅ 0 K
  refine ⟨k, hk, hirr, ?_⟩
  intro a ha b
  exact hall a ha (MvPolynomial.C b) (by simp [MvPolynomial.vars_C])
    (by simp [MvPolynomial.totalDegree_C])

/-- Conditional rank criterion with a common binomial stage for all relations. -/
theorem CX_BR.finite_inequality_iff_finite_response_rank (h : CX_BR) :
    AHVRFiniteInequality ↔
      ∃ᶠ N in atTop, FiniteDimensional ℚ (brResponseSpace N) :=
  algebraicIndependent_iff_ahvr_finite_inequality.symm.trans
    h.algebraicIndependent_iff_finite_response_rank

/-- With the diagonal choice k = N the old inequality is equivalent to
a fixed threshold on just the centered finite binomial response. -/
theorem ahvr_finite_inequality_iff_centered :
    AHVRFiniteInequality ↔
      ∀ p : Poly, p ≠ 0 → ∃ᶠ N in atTop, 1 < ‖brRead (brCentered N * p) N‖ :=
  algebraicIndependent_iff_ahvr_finite_inequality.symm.trans
    (algebraicIndependent_iff_brRead_schedule id (Eventually.of_forall fun _ => le_rfl))

/-- Local rational rank and the centered finite response give the same
target, even with arbitrarily small positive windows and late indices. -/
theorem CX_BR.local_rank_iff_centered (h : CX_BR)
    (K : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ N, 0 < ε N) :
    (∀ p : Poly, Relation p → ∃ᶠ N in atTop,
      FiniteDimensional ℚ (brLocalResponseSpace p N (K N) (ε N))) ↔
      ∀ p : Poly, p ≠ 0 → ∃ᶠ N in atTop, 1 < ‖brRead (brCentered N * p) N‖ :=
  (h.algebraicIndependent_iff_local_response_rank K ε hε).symm.trans
    (algebraicIndependent_iff_brRead_schedule id (Eventually.of_forall fun _ => le_rfl))

/-- Under CX_BR a single increasing sequence of rationally independent
centered values works for all traces, with a prescribed positive tolerance.
The finite inequality is equivalent to cofinal returns of null traces. -/
theorem CX_BR.finite_inequality_iff_trace_return (h : CX_BR)
    (δ : ℕ → ℝ) (hδ : ∀ N, 0 < δ N) :
    ∃ k : ℕ → ℕ, BRTraceSchedule k ∧
      (∀ p : Poly, Relation p → ∀ᶠ N in atTop, ‖brTrace k p N‖ < δ N) ∧
      (AHVRFiniteInequality ↔ BRTraceReturn k) := by
  obtain ⟨k, s, _, hsmall⟩ := h.exists_trace_schedule (fun _ => ⊥) (fun _ => by infer_instance)
    δ hδ
  exact ⟨k, s, hsmall, algebraicIndependent_iff_ahvr_finite_inequality.symm.trans
    s.algebraicIndependent_iff_return⟩

end Secondgen.Admission
