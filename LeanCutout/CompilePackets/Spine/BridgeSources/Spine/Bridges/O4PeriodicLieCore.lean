import Spine.Bridges.O4PeriodicTangent

/-! # O4: physical periodic Lie core by the antisymmetric tensor

The actual physical tensor h_j k_i - k_j h_i has rapidly decaying
Haar coefficients. Its Fourier divergence is already transverse
and has zero mean, before any Leray projection. Native scalar
synthesis identifies this construction with the actual spatial
vector-field commutator.

This candidate discharges the algebraic physical bracket calibration.
Joint continuity in the original Fréchet topology remains a separate
jet-product estimate. It is not replaced by continuity in the weaker
critical Hilbert norm. Source candidate, no compiler receipt.
-/
namespace AttackOnStokes.Bridges.O4PeriodicLieCore

open MeasureTheory Set Filter UnitAddTorus ModifiedNSE
open O4PeriodicHalfLine O4PeriodicDataTower O4PeriodicPhysicalData
open scoped ENNReal Topology ContDiff BigOperators ComplexConjugate Classical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable (q : ℕ)

abbrev Torus := D2_TORUS.Torus (q+2)
abbrev Space := Periodic.Space (q+2)
abbrev Mode := D2_TORUS.Frequency (q+2)
abbrev CMap := C(Torus q,ℂ)

/-- The literal antisymmetric physical tensor, not a projected product. -/
def tensor (h k : PhysicalData q) (j i : Fin (q+2)) : CMap q :=
  D2_TORUS.componentMap h.property j * D2_TORUS.componentMap k.property i -
  D2_TORUS.componentMap k.property j * D2_TORUS.componentMap h.property i

theorem tensor_eval (h k : PhysicalData q) (j i : Fin (q+2)) (x : Torus q) :
    tensor q h k j i x =
      ((h.val x j*k.val x i-k.val x j*h.val x i : ℝ):ℂ) := by
  simp [tensor,D2_TORUS.componentMap]

theorem tensor_swap (h k : PhysicalData q) (j i : Fin (q+2)) :
    tensor q h k i j = -tensor q h k j i := by
  ext x
  rw [ContinuousMap.neg_apply,tensor_eval,tensor_eval]
  push_cast
  ring

def tensorCoeff (h k : PhysicalData q) (j i : Fin (q+2)) (l : Mode q) : ℂ :=
  mFourierCoeff (tensor q h k j i) l

theorem tensorCoeff_swap (h k : PhysicalData q) (j i : Fin (q+2)) (l : Mode q) :
    tensorCoeff q h k i j l = -tensorCoeff q h k j i l := by
  simp only [tensorCoeff,← D2_TORUS.haarCoefficient_eq,tensor_swap q h k j i,map_neg]

private theorem tensor_lift_smooth (h k : PhysicalData q) (j i : Fin (q+2)) :
    ContDiff ℝ ∞ (fun x : Space q => tensor q h k j i (Periodic.quotientPoint x)) := by
  have H (v : PhysicalData q) (l : Fin (q+2)) :
      ContDiff ℝ ∞ (fun x : Space q => v.val (Periodic.quotientPoint x) l) :=
    (EuclideanSpace.proj (𝕜:=ℝ) l).contDiff.comp v.property.1
  simp_rw [tensor_eval]
  exact Complex.ofRealCLM.contDiff.comp
    (((H h j).mul (H k i)).sub ((H k j).mul (H h i)))

/-- Rapid moments come from the general scalar Fourier power estimate.
The tensor components need not individually be solenoidal or mean zero. -/
theorem tensor_moments (h k : PhysicalData q) (j i : Fin (q+2)) (m : ℕ) :
    Summable (fun l : Mode q => LatticeMoments.wienerWeight m l *
      ‖tensorCoeff q h k j i l‖) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (q+2) => ℝ)).symm
  have hs : ContDiff ℝ ∞ (fun x : Fin (q+2) → ℝ =>
      tensor q h k j i (fun a => (x a : UnitAddCircle))) :=
    (tensor_lift_smooth q h k j i).comp e.contDiff
  obtain ⟨C,hC⟩ := DimensionInitial.scalar_coefficient_power_bound
    (tensor q h k j i) hs (m+(q+2+1))
  exact LatticeMoments.moment_summable_of_power_bound
    (tensorCoeff q h k j i) m C hC

theorem tensorCoeff_reality (h k : PhysicalData q) (j i : Fin (q+2)) (l : Mode q) :
    tensorCoeff q h k j i (-l) = star (tensorCoeff q h k j i l) := by
  unfold tensorCoeff mFourierCoeff
  simp only [neg_neg,smul_eq_mul,Complex.star_def]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [mFourier_neg,tensor_eval]

/-- Fourier divergence of the antisymmetric tensor. -/
def bracketCoeff (h k : PhysicalData q) : D2_TORUS.Coefficients (q+2) :=
  fun l i => ∑ j : Fin (q+2),
    PhysicalFourierSynthesis.derivativeSymbol j l * tensorCoeff q h k j i l

theorem bracketCoeff_zero (h k : PhysicalData q) (i : Fin (q+2)) :
    bracketCoeff q h k 0 i = 0 := by
  simp [bracketCoeff,PhysicalFourierSynthesis.derivativeSymbol]

theorem bracketCoeff_reality (h k : PhysicalData q) (l : Mode q) (i : Fin (q+2)) :
    bracketCoeff q h k (-l) i = star (bracketCoeff q h k l i) := by
  unfold bracketCoeff
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [tensorCoeff_reality]
  simp [PhysicalFourierSynthesis.derivativeSymbol]

/-- Antisymmetry annihilates the double divergence mode by mode.
In particular no additional pressure correction is introduced. -/
theorem bracketCoeff_transverse (h k : PhysicalData q) (l : Mode q) :
    ∑ i : Fin (q+2), (l i : ℂ)*bracketCoeff q h k l i = 0 := by
  let c : ℂ := 2*(Real.pi:ℂ)*Complex.I
  let s : ℂ := ∑ i : Fin (q+2), ∑ j : Fin (q+2),
    (l i:ℂ)*(l j:ℂ)*tensorCoeff q h k j i l
  have hs : s = -s := by
    conv_lhs => unfold s; rw [Finset.sum_comm]
    unfold s
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [tensorCoeff_swap q h k j i l]
    ring
  have hz : s = 0 := by
    have H : (2:ℂ)*s=0 := by linear_combination hs
    exact (mul_eq_zero.mp H).resolve_left (by norm_num)
  calc
    _ = c*s := by
      unfold bracketCoeff s c
      simp only [PhysicalFourierSynthesis.derivativeSymbol,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hz,mul_zero]

theorem bracketCoeff_moments (h k : PhysicalData q) (m : ℕ) (i : Fin (q+2)) :
    Summable (fun l : Mode q => D2_TORUS.Primes.weight m l *
      ‖bracketCoeff q h k l i‖) := by
  let b (j : Fin (q+2)) (l : Mode q) :=
    PhysicalFourierSynthesis.derivativeSymbol j l * tensorCoeff q h k j i l
  have hb (j : Fin (q+2)) : Summable (fun l : Mode q =>
      D2_TORUS.Primes.weight m l * ‖b j l‖) :=
    PhysicalFourierSynthesis.derivative_moments
      (tensorCoeff q h k j i) (tensor_moments q h k j i) j m
  have H := summable_finset_sum (s:=Finset.univ)
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin (q+2)))) => hb j)
  apply Summable.of_nonneg_of_le (fun l => by unfold D2_TORUS.Primes.weight; positivity) _
    (show Summable (fun l : Mode q => ∑ j : Fin (q+2),
      D2_TORUS.Primes.weight m l * ‖b j l‖) from H)
  intro l
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by
    unfold D2_TORUS.Primes.weight
    positivity)

/-- The full native D2 smooth solenoidal Fourier constraint, not
merely a finite-mode or critical-energy condition. -/
theorem GGH_PERIODIC_PHYSICAL_BRACKET_CONSTRAINT (h k : PhysicalData q) :
    D2_TORUS.Primes.Constraint (bracketCoeff q h k) :=
  ⟨bracketCoeff_moments q h k,bracketCoeff_zero q h k,
    bracketCoeff_reality q h k,bracketCoeff_transverse q h k⟩

def bracketData (h k : PhysicalData q) : PhysicalData q :=
  ⟨PhysicalFourierSynthesis.field (bracketCoeff q h k),
    D2_TORUS.reconstructed_admissible (GGH_PERIODIC_PHYSICAL_BRACKET_CONSTRAINT q h k)⟩

theorem bracketData_coeff (h k : PhysicalData q) :
    Physical.coeff (bracketData q h k).val = bracketCoeff q h k :=
  D2_TORUS.reconstructed_coeff (GGH_PERIODIC_PHYSICAL_BRACKET_CONSTRAINT q h k)

/-- Actual tensor synthesis, with no nonlinear solution assumption. -/
theorem tensor_synthesis (h k : PhysicalData q) (j i : Fin (q+2)) (x : Torus q) :
    PhysicalFourierSynthesis.scalar (tensorCoeff q h k j i) x = tensor q h k j i x := by
  have hs : Summable (fun l : Mode q => ‖tensorCoeff q h k j i l‖) := by
    simpa [LatticeMoments.wienerWeight] using tensor_moments q h k j i 0
  have hsum : Summable (mFourierCoeff (tensor q h k j i)) := Summable.of_norm hs
  calc
    _ = ∑' l : Mode q, mFourierCoeff (tensor q h k j i) l * mFourier l x := by
      unfold PhysicalFourierSynthesis.scalar
      apply tsum_congr
      intro l
      exact mul_comm _ _
    _ = _ := by
      simpa only [smul_eq_mul] using
        (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum x).tsum_eq

/-- The reconstructed bracket is the literal divergence of the
physical antisymmetric tensor. -/
theorem bracketData_eval (h k : PhysicalData q) (x : Torus q) (i : Fin (q+2)) :
    (bracketData q h k).val x i =
      ∑ j : Fin (q+2), Periodic.coordinateDerivative
        (fun y => h.val y j*k.val y i-k.val y j*h.val y i) j x := by
  let b (j : Fin (q+2)) (l : Mode q) :=
    PhysicalFourierSynthesis.derivativeSymbol j l * tensorCoeff q h k j i l
  have hs (j : Fin (q+2)) : Summable (fun l : Mode q => mFourier l x*b j l) := by
    apply Summable.of_norm_bounded
    · simpa [LatticeMoments.wienerWeight,b] using
        PhysicalFourierSynthesis.derivative_moments (tensorCoeff q h k j i)
          (tensor_moments q h k j i) j 0
    · intro l
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right ((mFourier l).norm_coe_le_norm x)
        (norm_nonneg _)).trans_eq (by simp [mFourier_norm])
  have he (j : Fin (q+2)) :
      Periodic.coordinateDerivative
        (fun y => h.val y j*k.val y i-k.val y j*h.val y i) j x =
        (PhysicalFourierSynthesis.scalar (b j) x).re := by
    have H := PhysicalFourierSynthesis.coordinateDerivative_scalar
      (tensorCoeff q h k j i) (tensor_moments q h k j i) j x
    simp_rw [tensor_synthesis q h k j i,tensor_eval,Complex.ofReal_re] at H
    exact H
  simp_rw [he]
  change (∑' l : Mode q, mFourier l x * ∑ j : Fin (q+2), b j l).re =
    ∑ j : Fin (q+2), (∑' l : Mode q, mFourier l x*b j l).re
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun j (_ : j ∈ Finset.univ) => hs j),Complex.re_sum]

/-- Canonical bracket operation on the original smooth datum tower,
with its literal physical Fourier coefficients. -/
def bracket (h k : DataTower q) : DataTower q :=
  encodeTower q (bracketData q (decodeTower q h) (decodeTower q k))

theorem bracket_decode (h k : DataTower q) :
    decodeTower q (bracket q h k) = bracketData q (decodeTower q h) (decodeTower q k) :=
  decode_encodeTower q _

theorem bracket_lift_divergence (h k : DataTower q) (x : Space q) (i : Fin (q+2)) :
    O4PeriodicTangent.physicalLift q (bracket q h k) x i =
      ∑ j : Fin (q+2), Periodic.coordinateDerivative
        (fun y => (decodeTower q h).val y j*(decodeTower q k).val y i-
          (decodeTower q k).val y j*(decodeTower q h).val y i)
        j (Periodic.quotientPoint x) := by
  change (decodeTower q (bracket q h k)).val (Periodic.quotientPoint x) i = _
  rw [bracket_decode]
  exact bracketData_eval q _ _ _ _

#check @GGH_PERIODIC_PHYSICAL_BRACKET_CONSTRAINT
#check @bracketData_coeff
#check @bracketData_eval
#check @bracket_lift_divergence

end
end AttackOnStokes.Bridges.O4PeriodicLieCore
