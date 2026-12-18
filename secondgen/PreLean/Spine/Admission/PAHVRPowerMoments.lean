import PreLean.Spine.Admission.PAHVRVandermonde
import PreLean.Spine.Admission.PAHVRSampling

/-!
# Consecutive moments on a prescribed block of prime powers

The support and shifts are explicit. These moments are restricted to the
chosen block. The recovered gradient evaluates the original transform
and the full, multiplicity-counted spectral responses.
-/
noncomputable section

namespace Secondgen.Admission
open Secondgen.Foundations

def ahvrPowerAtoms (I : Finset Index) (a b : ℕ) (p : Poly)
    (j : Fin (jetClosure I).card) : ℂ :=
  mangoldtBeta I p (powerAtomIndex a b j.val)

def ahvrPowerMoments (I : Finset Index) (a b B : ℕ) (p : Poly)
    (r : Fin (jetClosure I).card) : ℂ :=
  ∑ j : Fin (jetClosure I).card, ahvrPowerAtoms I a b p j *
    (point (powerAtomIndex a b j.val) : ℂ) ^ (B + 1 + r.val)

/-- Forward matrix on the completed chart. The inverse depends only on
the indices and the two starting positions, once the prime is fixed. -/
def ahvrPowerEncoder (I : Finset Index) {a : ℕ} (ha : Nat.Prime a) (b B : ℕ) :
    (↥(jetClosure I) → ℂ) ≃ₗ[ℂ] (Fin (jetClosure I).card → ℂ) :=
  (ahvrPowerEquiv (jetClosure_closed I) ha b).trans
    (ahvrPowerMixEquiv ha b B (jetClosure I).card)

def ahvrPaddedGradient (I : Finset Index) (p : Poly) (i : ↥(jetClosure I)) : ℂ :=
  if i.val ∈ I then gradient p i else 0

theorem ahvrPowerAtoms_eq (I : Finset Index) (a b : ℕ) (p : Poly) :
    ahvrPowerAtoms I a b p = ahvrPowerMap (jetClosure I) a b (ahvrPaddedGradient I p) := by
  funext j
  exact mangoldtBeta_pad (subset_jetClosure I) p (powerAtomIndex a b j.val)

theorem ahvrPowerMoments_eq (I : Finset Index) {a : ℕ} (ha : Nat.Prime a)
    (b B : ℕ) (p : Poly) :
    ahvrPowerMoments I a b B p = ahvrPowerEncoder I ha b B (ahvrPaddedGradient I p) := by
  change ahvrPowerMix a b B (jetClosure I).card (ahvrPowerAtoms I a b p) = _
  rw [ahvrPowerAtoms_eq]
  rfl

/-- Undo the finite moment transform and retain the original coordinates. -/
def ahvrPowerDecode (I : Finset Index) {a : ℕ} (ha : Nat.Prime a) (b B : ℕ)
    (y : Fin (jetClosure I).card → ℂ) (i : I) : ℂ :=
  (ahvrPowerEncoder I ha b B).symm y ⟨i.val, subset_jetClosure I i.property⟩

theorem ahvrPowerDecode_exact (I : Finset Index) {a : ℕ} (ha : Nat.Prime a)
    (b B : ℕ) (p : Poly) :
    ahvrPowerDecode I ha b B (ahvrPowerMoments I a b B p) = ahvrGradient I p := by
  funext i
  rw [ahvrPowerDecode, ahvrPowerMoments_eq I ha, LinearEquiv.symm_apply_apply]
  exact if_pos i.property

theorem pTransform_from_power_block (I : Finset Index) {a : ℕ} (ha : Nat.Prime a)
    (b B : ℕ) (p : Poly) (z : ℂ) (hz : ‖z‖ < 1) :
    (∑ i : I, ahvrPowerDecode I ha b B (ahvrPowerMoments I a b B p) i * pTransformJet z i) =
      A6.atomicTransform (pAtoms I p) z := by
  rw [ahvrPowerDecode_exact, pTransform_eq_pairing I p z hz]
  exact I.sum_attach (fun i => gradient p i * pTransformJet z i)

theorem ahvr_spectrum_from_power_block (I : Finset Index) {a : ℕ} (ha : Nat.Prime a)
    (b B : ℕ) (p : Poly) (s : ℝ) :
    (∑ i : I, ahvrPowerDecode I ha b B (ahvrPowerMoments I a b B p) i *
        (ahvrCorrectionJet s i - ahvrSpectralJet s i)) = ahvrSpectralResponse I p s := by
  rw [ahvrPowerDecode_exact]
  unfold ahvrGradient
  rw [Finset.univ_eq_attach I, I.sum_attach (fun i =>
    gradient p i * (ahvrCorrectionJet s i - ahvrSpectralJet s i))]
  simp only [ahvrSpectralResponse, PFunctional, mul_sub, Finset.sum_sub_distrib]

/-- At least one of the first d powers of two has a surviving coefficient.
The zero-based index of this atom is strictly below 2^d. -/
theorem exists_ahvr_dyadic_atom (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ j : Fin (jetClosure I).card, powerAtomIndex 2 0 j.val < 2 ^ (jetClosure I).card ∧
      mangoldtBeta I p (powerAtomIndex 2 0 j.val) ≠ 0 := by
  have hn : ahvrPowerAtoms I 2 0 p ≠ 0 := by
    intro hz
    rw [ahvrPowerAtoms_eq] at hz
    have hzero := ahvrPowerMap_injective (jetClosure_closed I) Nat.prime_two 0
      (hz.trans (map_zero _).symm)
    obtain ⟨i, hi, hne⟩ := hg
    apply hne
    simpa only [ahvrPaddedGradient, if_pos hi, Pi.zero_apply] using
      congrFun hzero ⟨i, subset_jetClosure I hi⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  refine ⟨j, ?_, hj⟩
  have hstep : 0 + j.val + 1 ≤ (jetClosure I).card := by
    rw [zero_add]
    exact Nat.succ_le_of_lt j.isLt
  have hpow := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hstep
  have he := powerAtomIndex_succ (by decide : 1 < (2 : ℕ)) 0 j.val
  omega

end Secondgen.Admission
