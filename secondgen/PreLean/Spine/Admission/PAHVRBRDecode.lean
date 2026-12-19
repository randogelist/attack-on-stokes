import PreLean.Spine.Admission.PAHVRBRExtraction
import PreLean.Spine.Admission.PAHVRPowerMoments
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Gradient recovery from a fixed block of prime powers

The observations determine an estimate for each power from a^(b+1) through
a^(b+d), where d is the size of the completed chart. The inverse matrix
is fixed before observing the sequence. Its output on the original chart
also recovers each fixed tangent pairing.
-/

noncomputable section

namespace Secondgen.Admission

open Filter Secondgen.Foundations
open scoped Topology

def brPowerEstimates (I : Finset Index) (a b : ℕ) (u : ℕ → ℂ) (N : ℕ)
    (j : Fin (jetClosure I).card) : ℂ :=
  brEstimate u (powerAtomIndex a b j.val) N

/-- Invert the prime-power rows and discard the padding coordinates. -/
def brDecode (I : Finset Index) {a : ℕ} (ha : Nat.Prime a) (b : ℕ)
    (u : ℕ → ℂ) (N : ℕ) (i : I) : ℂ :=
  (ahvrPowerEquiv (jetClosure_closed I) ha b).symm (brPowerEstimates I a b u N)
    ⟨i.val, subset_jetClosure I i.property⟩

def brDecodedPairing (I : Finset Index) {a : ℕ} (ha : Nat.Prime a) (b : ℕ)
    (u : ℕ → ℂ) (h : Index → ℂ) (N : ℕ) : ℂ :=
  ∑ i : I, brDecode I ha b u N i * h i

variable (I : Finset Index) {a : ℕ} (ha : Nat.Prime a) (b : ℕ)

/-- Every estimate uses a common finite window whose length is independent of N. -/
theorem brDecode_congr (N : ℕ) {u v : ℕ → ℂ}
    (h : ∀ i, N ≤ i → i ≤ N + (a ^ (b + (jetClosure I).card) - 2) → u i = v i) :
    brDecode I ha b u N = brDecode I ha b v N := by
  have he : brPowerEstimates I a b u N = brPowerEstimates I a b v N := by
    funext j
    unfold brPowerEstimates
    apply brEstimate_congr
    intro i hi hu
    have hx : b + j.val + 1 ≤ b + (jetClosure I).card := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.succ_le_of_lt j.isLt) b
    have hp := pow_le_pow_right₀ ha.one_lt.le hx
    apply h i hi
    unfold powerAtomIndex at hu
    omega
  funext i
  simp only [brDecode, he]

variable (p : Poly) (hI : p.vars ⊆ I)

include hI

/-- Convergence on the chosen finite block suffices, even if the chart
contains extra coordinates beyond the variables of the polynomial. -/
theorem brDecode_of_estimates (u : ℕ → ℂ)
    (h : ∀ j : Fin (jetClosure I).card, Tendsto (brEstimate u (powerAtomIndex a b j.val))
      atTop (𝓝 (mangoldtBeta p.vars p (powerAtomIndex a b j.val)))) :
    Tendsto (brDecode I ha b u) atTop (𝓝 (ahvrGradient I p)) := by
  have he (m : ℕ) : mangoldtBeta I p m = mangoldtBeta p.vars p m :=
    congrArg (fun z : ℂ => (ArithmeticFunction.vonMangoldt (m + 1) : ℂ) * z)
      (PFunctional_eq_vars I p hI (fun i => ((GP.weight m * GP.feature i.1 i.2 m : ℝ) : ℂ)))
  have hv : Tendsto (brPowerEstimates I a b u) atTop (𝓝 (ahvrPowerAtoms I a b p)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    rw [ahvrPowerAtoms, he]
    exact h j
  let E := ahvrPowerEquiv (jetClosure_closed I) ha b
  have hc : Continuous E.symm := E.symm.toLinearMap.continuous_of_finiteDimensional
  have ht : Tendsto (fun N => E.symm (brPowerEstimates I a b u N)) atTop
      (𝓝 (E.symm (ahvrPowerAtoms I a b p))) := (hc.tendsto _).comp hv
  have hE : ahvrPowerAtoms I a b p = E (ahvrPaddedGradient I p) :=
    ahvrPowerAtoms_eq I a b p
  rw [hE, E.symm_apply_apply] at ht
  apply tendsto_pi_nhds.mpr
  intro i
  have hi : ahvrPaddedGradient I p ⟨i.val, subset_jetClosure I i.property⟩ =
      ahvrGradient I p i := if_pos i.property
  rw [← hi]
  exact tendsto_pi_nhds.mp ht ⟨i.val, subset_jetClosure I i.property⟩

variable (k l : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N)

include hk hl

theorem brDecode_limit :
    Tendsto (brDecode I ha b (brAdjusted p k l)) atTop (𝓝 (ahvrGradient I p)) :=
  brDecode_of_estimates I ha b p hI (brAdjusted p k l) fun j =>
    brEstimate_limit p k l hk hl (powerAtomIndex a b j.val)

theorem brDecode_relation_limit (hp : Relation p) :
    Tendsto (brDecode I ha b (brDifference p k l)) atTop (𝓝 (ahvrGradient I p)) :=
  brDecode_of_estimates I ha b p hI (brDifference p k l) fun j =>
    brEstimate_relation_limit p k l hk hl hp (powerAtomIndex a b j.val)

theorem brDecodedPairing_limit (h : Index → ℂ) :
    Tendsto (brDecodedPairing I ha b (brAdjusted p k l) h) atTop (𝓝 (PFunctional I p h)) := by
  have he : (∑ i : I, ahvrGradient I p i * h i) = PFunctional I p h :=
    I.sum_attach (fun i => gradient p i * h i)
  rw [← he]
  unfold brDecodedPairing
  refine tendsto_finsetSum Finset.univ ?_
  intro i _
  exact (tendsto_pi_nhds.mp (brDecode_limit I ha b p hI k l hk hl) i).mul_const (h i)

theorem brDecode_spectral_limit (s : ℝ) :
    Tendsto (brDecodedPairing I ha b (brAdjusted p k l)
      (fun i => ahvrCorrectionJet s i - ahvrSpectralJet s i))
      atTop (𝓝 (ahvrSpectralResponse I p s)) := by
  simpa only [ahvrSpectralResponse, PFunctional, mul_sub, Finset.sum_sub_distrib] using
    brDecodedPairing_limit I ha b p hI k l hk hl
      (fun i => ahvrCorrectionJet s i - ahvrSpectralJet s i)

/-- A single decoded gradient suffices uniformly on a closed subdisk. -/
theorem brDecode_transform_limit (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    TendstoUniformlyOn
      (fun N z => brDecodedPairing I ha b (brAdjusted p k l) (pTransformJet z) N)
      (A6.atomicTransform (pAtoms I p)) atTop {z : ℂ | ‖z‖ ≤ ρ} := by
  obtain ⟨C, _, hC⟩ := exists_pTransform_bound I ρ hρ hr
  have ht : Tendsto (fun N => C * ‖brDecode I ha b (brAdjusted p k l) N - ahvrGradient I p‖)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (((brDecode_limit I ha b p hI k l hk hl).sub
        (tendsto_const_nhds (x := ahvrGradient I p))).norm.const_mul C)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with N hN
  intro z hz
  change ‖z‖ ≤ ρ at hz
  have he : (∑ i : I, ahvrGradient I p i * pTransformJet z i) =
      A6.atomicTransform (pAtoms I p) z := by
    rw [pTransform_eq_pairing I p z (hz.trans_lt hr)]
    exact I.sum_attach (fun i => gradient p i * pTransformJet z i)
  rw [dist_comm, dist_eq_norm, ← he, brDecodedPairing, ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  exact lt_of_le_of_lt (hC z hz (brDecode I ha b (brAdjusted p k l) N - ahvrGradient I p)) hN

end Secondgen.Admission
