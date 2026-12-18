import PreLean.Spine.Admission.PAHVRSpectral
import PreLean.Spine.Admission.PAHVRTail

/-!
# Sampling a finite gradient at positive even AHVR shifts

The full and windowed matrices below act on all complex coordinate vectors.
This allows us to change the inverse when we truncate the spectrum.
-/
noncomputable section

namespace Secondgen.Admission
open AHVR.PrimeReconstruction

def ahvrSampleShift (n : ℕ) : ℝ := ((2 * n : ℕ) : ℝ)

theorem ahvrSampleShift_nonneg (n : ℕ) : 0 ≤ ahvrSampleShift n := Nat.cast_nonneg _

variable {I : Finset Index}

private def rows (k : I → Index → ℂ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun v r := ∑ i : I, v i * k r i
  map_add' v w := by
    funext r
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

def ahvrFullMap (q : I → ℕ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  rows (fun r i => ahvrCorrectionJet (ahvrSampleShift (q r)) i -
    ahvrSpectralJet (ahvrSampleShift (q r)) i)

def ahvrWindowMap (q : I → ℕ) (R : ℕ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  rows (fun r i => ahvrCorrectionJet (ahvrSampleShift (q r)) i -
    (zeroStatistic (1 : DirichletCharacter ℂ 1)
      (ahvrZeroTest (ahvrSampleShift (q r)) (ahvrSampleShift_nonneg _) R i) : ℂ))

def ahvrGradient (I : Finset Index) (p : Poly) (i : I) := gradient p i

private theorem rows_gradient (k : I → Index → ℂ) (p : Poly) (r : I) :
    rows k (ahvrGradient I p) r = PFunctional I p (k r) :=
  I.sum_attach (fun i => gradient p i * k r i)

theorem ahvrFullMap_gradient (q : I → ℕ) (p : Poly) (r : I) :
    ahvrFullMap q (ahvrGradient I p) r = ahvrSpectralResponse I p (ahvrSampleShift (q r)) := by
  rw [ahvrFullMap, rows_gradient]
  simp only [ahvrSpectralResponse, PFunctional, mul_sub, Finset.sum_sub_distrib]

theorem ahvrWindowMap_gradient (q : I → ℕ) (p : Poly) (R : ℕ) (r : I) :
    ahvrWindowMap q R (ahvrGradient I p) r =
      ahvrWindowResponse I p (ahvrSampleShift (q r)) (ahvrSampleShift_nonneg _) R := by
  rw [ahvrWindowMap, rows_gradient]
  simp only [ahvrWindowResponse, PFunctional, mul_sub, Finset.sum_sub_distrib]

/-- We can discard any prescribed initial block, then select exactly one shift
per coordinate. The induced sampling matrix is invertible on the entire space. -/
theorem exists_ahvr_full_basis (I : Finset Index) (B : ℕ) :
    ∃ q : I → ℕ, Function.Injective q ∧ (∀ r, B < q r) ∧
      ∃ E : (I → ℂ) ≃ₗ[ℂ] (I → ℂ), ∀ v, E v = ahvrFullMap q v := by
  obtain ⟨q, hq, hB, E, hE⟩ := exists_ahvr_sample_equiv I B
  refine ⟨q, hq, hB, E, fun v => ?_⟩
  funext r
  rw [hE]
  change _ = ∑ i : I, v i * (ahvrCorrectionJet (ahvrSampleShift (q r)) i -
    ahvrSpectralJet (ahvrSampleShift (q r)) i)
  refine Finset.sum_congr rfl ?_
  intro i _
  have hs := ahvrSampleShift_nonneg (q r)
  have he : -2 < (ahvrSampleShift (q r) : ℂ).re := by rw [Complex.ofReal_re]; linarith
  rw [ahvrSpectralJet_eq_germ _ hs, ahvr_germ_jet_eq _ he, sub_sub_cancel,
    ahvrSampleShift, Complex.ofReal_natCast, ahvrEven]

/-- Fewer complex-linear scalar measurements cannot recover arbitrary vectors. -/
theorem ahvr_sampling_lower_bound (I : Finset Index) {J : Type} [Fintype J]
    (L : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (h : Function.Injective L) :
    I.card ≤ Fintype.card J := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    (LinearMap.finrank_le_finrank_of_injective h)

private def entryBound (q : I → ℕ) (r i : I) : ℝ :=
  ahvrKernelBound i.val.2 (ahvrArgument (ahvrSampleShift (q r)) i)

private theorem entryBound_nonneg (q : I → ℕ) (r i : I) : 0 ≤ entryBound q r i :=
  ahvrKernelBound_nonneg _ (ahvrArgument_gt (ahvrSampleShift_nonneg (q r)) i)

/-- A single total entry bound also dominates each row sum. -/
def ahvrSamplingBound (q : I → ℕ) : ℝ := ∑ r : I, ∑ i : I, entryBound q r i

theorem ahvrSamplingBound_nonneg (q : I → ℕ) : 0 ≤ ahvrSamplingBound q :=
  Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun i _ => entryBound_nonneg q r i

private theorem jet_error (q : I → ℕ) (R : ℕ) (r i : I) :
    ‖ahvrSpectralJet (ahvrSampleShift (q r)) i -
      (zeroStatistic (1 : DirichletCharacter ℂ 1)
        (ahvrZeroTest (ahvrSampleShift (q r)) (ahvrSampleShift_nonneg _) R i) : ℂ)‖ ≤
      entryBound q r i * ahvrReferenceTail R := by
  rw [norm_sub_rev, ahvrSpectralJet, ← Complex.ofReal_sub, Complex.norm_real]
  exact ahvrWindow_error i.val.2 (ahvrArgument_gt (ahvrSampleShift_nonneg (q r)) i) R

/-- The window error is uniform over the unit ball of coordinate vectors. -/
theorem ahvr_sampling_error (q : I → ℕ) (R : ℕ) (v : I → ℂ) :
    ‖ahvrWindowMap q R v - ahvrFullMap q v‖ ≤
      ahvrSamplingBound q * ahvrReferenceTail R * ‖v‖ := by
  have ht := ahvrReferenceTail_nonneg R
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (ahvrSamplingBound_nonneg q) ht) (norm_nonneg v))).mpr
  intro r
  have hrow : (∑ i : I, entryBound q r i) ≤ ahvrSamplingBound q :=
    Finset.single_le_sum (f := fun s : I => ∑ i : I, entryBound q s i)
      (fun s _ => Finset.sum_nonneg fun i _ => entryBound_nonneg q s i) (Finset.mem_univ r)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hrow ht) (norm_nonneg v))
  simp only [Pi.sub_apply, ahvrWindowMap, ahvrFullMap, rows, LinearMap.coe_mk,
    AddHom.coe_mk, ← Finset.sum_sub_distrib, ← mul_sub, sub_sub_sub_cancel_left,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul, mul_comm ‖v i‖]
  exact mul_le_mul (jet_error q R r i) (norm_le_pi_norm v i) (norm_nonneg _)
    (mul_nonneg (entryBound_nonneg q r i) ht)

end Secondgen.Admission
