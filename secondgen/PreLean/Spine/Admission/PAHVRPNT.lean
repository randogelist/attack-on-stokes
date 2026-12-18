import PreLean.Spine.Admission.PAHVRSampling
import PreLean.Spine.Admission.PAHVRInverse

/-!
# Exact recovery of the original transform with compact AHVR tests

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

end Secondgen.Admission
