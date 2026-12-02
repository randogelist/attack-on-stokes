import Emperor.Index
import SingularClosure.SmoothDatumSobolev
import SingularClosure.SobolevSmoothRealization

/-! Fourier analysis of actual smooth periodic physical fields on the unit three-torus. -/

set_option autoImplicit false

open MeasureTheory Set SingularClosure
open scoped BigOperators ContDiff

namespace Emperor

noncomputable section

abbrev AllWeightedMoments (c : FourierCoeff) : Prop := Rapid c

/-- Smoothness and unit-periodicity alone give absolute moments of every order. -/
theorem smoothPeriodic_weightedMoments (a : Field)
    (ha : ContDiff ℝ ∞ a) (hp : SpatialPeriodic a) :
    AllWeightedMoments (datumFourierCoeff a) := by
  intro m i
  exact sobolev_weighted_component_summable m (datumFourierCoeff a)
    (SMOOTH_DATUM_MEM_TORUS_SOBOLEV (m + 2) a ha hp) i

/-- The chosen lattice weight controls each phase derivative in the Fourier expansion. -/
theorem AllWeightedMoments.rapidScalar {c : FourierCoeff} (h : AllWeightedMoments c)
    (i : Fin 3) : RapidScalarFourier (fun k => c k i) := by
  intro m
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) _
    ((h m i).mul_left (fourierPhaseWeightConstant ^ m))
  intro k
  calc
    _ ≤ ‖c k i‖ * (fourierPhaseWeightConstant * torusSobolevWeight k) ^ m :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (fourierPhaseCLM_norm_le_weight k) m)
        (norm_nonneg _)
    _ = _ := by
      change _ = fourierPhaseWeightConstant ^ m * (torusSobolevWeight k ^ m * ‖c k i‖)
      rw [mul_pow]
      ring

/-- Absolute Fourier moments are bounded by a finite sum of physical derivative integrals. -/
theorem weightedMoment_le_decay (a : Field)
    (ha : ContDiff ℝ ∞ a) (hp : SpatialPeriodic a) (m : ℕ) (i : Fin 3) :
    (∑' k : Frequency, torusSobolevWeight k ^ m * ‖datumFourierCoeff a k i‖) ≤
      smoothDatumDecayConstant (m + 2) a *
        ∑' k : Frequency, (torusSobolevWeight k)⁻¹ ^ 4 := by
  let D := smoothDatumDecayConstant (m + 2) a
  have hterm (k : Frequency) :
      torusSobolevWeight k ^ m * ‖datumFourierCoeff a k i‖ ≤
        D * (torusSobolevWeight k)⁻¹ ^ 4 := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (torusSobolevWeight_pos k) 4)).2
    calc
      _ = torusSobolevWeight k ^ ((m + 2) + 2) * ‖datumFourierCoeff a k i‖ := by
        simp only [pow_add]
        ring
      _ ≤ D := smooth_datum_sobolev_decay (m + 2) a ha hp k i
  calc
    _ ≤ ∑' k : Frequency, D * (torusSobolevWeight k)⁻¹ ^ 4 :=
      (smoothPeriodic_weightedMoments a ha hp m i).tsum_le_tsum hterm
        (summable_torusSobolevWeight_inv_four.mul_left D)
    _ = _ := tsum_mul_left

private theorem restrictedIntegral_le_uniform {g : Vec → ℝ} {B : ℝ}
    (hI : IntegrableOn g unitCube volume) (hB : ∀ x ∈ unitCube, g x ≤ B) :
    (∫ x in unitCube, g x) ≤ volume.real unitCube * B := by
  have hC : IntegrableOn (fun _ : Vec => B) unitCube volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_unitCube
  simpa only [setIntegral_const, smul_eq_mul] using
    (setIntegral_mono_on hI hC isCompact_unitCube.measurableSet hB)

/-- A uniform bound on the field and its pure coordinate derivatives controls the
physical seminorm used above. All suprema here are taken on the actual period cube. -/
theorem fourierDecayConstant_le_uniform (a : Field) (ha : ContDiff ℝ ∞ a) (s : ℕ)
    (B : ℝ) (h0 : ∀ (i : Fin 3) (x : Vec), x ∈ unitCube → ‖a x i‖ ≤ B)
    (hs : ∀ (i j : Fin 3) (x : Vec), x ∈ unitCube →
      ‖iteratedCoordinateDerivative j s a x i‖ ≤ B) :
    fourierDecayConstant s a ≤ 12 * (volume.real unitCube * B) := by
  let V := volume.real unitCube * B
  have hbase (i : Fin 3) : (∫ x in unitCube, ‖a x i‖) ≤ V :=
    restrictedIntegral_le_uniform
      (((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp
        ha.continuous).norm.continuousOn.integrableOn_compact isCompact_unitCube) (h0 i)
  have hcoord (i j : Fin 3) : coordinateDerivativeL1 j s a i ≤ V :=
    restrictedIntegral_le_uniform (iteratedCoordinateDerivative_component_integrable j s a ha i)
      (hs i j)
  calc
    fourierDecayConstant s a ≤ ∑ i : Fin 3, (V + ∑ _j : Fin 3, V) :=
      Finset.sum_le_sum (fun i _ =>
        add_le_add (hbase i) (Finset.sum_le_sum (fun j _ => hcoord i j)))
    _ = 12 * (volume.real unitCube * B) := by simp [V] <;> ring

/-- The physical pure coordinate jet is the diagonal evaluation of the ordinary
iterated Fréchet derivative on a unit coordinate vector. -/
theorem pureJet_eq_iteratedFDeriv (a : Field) (ha : ContDiff ℝ ∞ a)
    (j : Fin 3) (s : ℕ) (x : Vec) :
    iteratedCoordinateDerivative j s a x =
      iteratedFDeriv ℝ s a x (fun _ => unitVector j) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ s a) x :=
      (contDiff_infty.mp ha (s + 1)).contDiffAt.differentiableAt_iteratedFDeriv
        (Nat.cast_lt.2 s.lt_succ_self)
    rw [hd.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ (iteratedCoordinateDerivative j s a) x (unitVector j) =
      fderiv ℝ (fun y => iteratedFDeriv ℝ s a y (fun _ => unitVector j)) x (unitVector j)
    rw [show iteratedCoordinateDerivative j s a =
      (fun y => iteratedFDeriv ℝ s a y (fun _ => unitVector j)) from funext ih]

theorem pureJet_component_norm_le (a : Field) (ha : ContDiff ℝ ∞ a)
    (i j : Fin 3) (s : ℕ) (x : Vec) :
    ‖iteratedCoordinateDerivative j s a x i‖ ≤ ‖iteratedFDeriv ℝ s a x‖ := by
  rw [pureJet_eq_iteratedFDeriv a ha j s x]
  apply (PiLp.norm_apply_le _ i).trans
  simpa [unitVector, EuclideanSpace.single] using
    (iteratedFDeriv ℝ s a x).le_opNorm (fun _ => unitVector j)

/-- An ordinary order-zero and order-s Fréchet jet bound suffices. -/
theorem fourierDecayConstant_le_frechetJets (a : Field) (ha : ContDiff ℝ ∞ a)
    (s : ℕ) (B : ℝ) (h0 : ∀ x ∈ unitCube, ‖a x‖ ≤ B)
    (hs : ∀ x ∈ unitCube, ‖iteratedFDeriv ℝ s a x‖ ≤ B) :
    fourierDecayConstant s a ≤ 12 * (volume.real unitCube * B) :=
  fourierDecayConstant_le_uniform a ha s B
    (fun i x hx => (PiLp.norm_apply_le (a x) i).trans (h0 x hx))
    (fun i j x hx => (pureJet_component_norm_le a ha i j s x).trans (hs x hx))

end

end Emperor
