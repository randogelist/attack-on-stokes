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
  have H := (hasSum_sum (s:=Finset.univ)
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin (q+2)))) => (hb j).hasSum)).summable
  apply Summable.of_nonneg_of_le (fun l => by unfold D2_TORUS.Primes.weight; positivity) _
    (show Summable (fun l : Mode q => ∑ j : Fin (q+2),
      D2_TORUS.Primes.weight m l * ‖b j l‖) by simpa only [Finset.sum_apply] using H)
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

/-- Quotient coordinate derivatives agree with the derivatives of
the actual smooth lift along the Euclidean coordinate basis. -/
theorem coordinateDerivative_lift (f : Torus q → ℝ)
    (hf : ContDiff ℝ ∞ (fun x : Space q => f (Periodic.quotientPoint x)))
    (j : Fin (q+2)) (x : Space q) :
    Periodic.coordinateDerivative f j (Periodic.quotientPoint x) =
      fderiv ℝ (fun y : Space q => f (Periodic.quotientPoint y)) x
        (EuclideanSpace.single j (1:ℝ)) := by
  let v := EuclideanSpace.single j (1:ℝ)
  let G := fun y : Space q => f (Periodic.quotientPoint y)
  have hl : HasDerivAt (fun r : ℝ => x+r • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hg : HasFDerivAt G (fderiv ℝ G x) x :=
    (hf.differentiable (by simp) x).hasFDerivAt
  have hd := hg.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hquot (r : ℝ) : Periodic.quotientPoint (x+r • v) =
      Function.update (Periodic.quotientPoint x) j
        (Periodic.quotientPoint x j+(r:UnitAddCircle)) := by
    funext l
    by_cases h : l=j
    · subst l
      simp [v,Periodic.quotientPoint,PiLp.add_apply,PiLp.smul_apply,
        PiLp.single_apply,AddCircle.coe_add]
    · simp [v,Periodic.quotientPoint,PiLp.add_apply,PiLp.smul_apply,
        PiLp.single_apply,h,Ne.symm h,Function.update_of_ne h]
  unfold Periodic.coordinateDerivative
  simp_rw [← hquot]
  exact hd.deriv

private abbrev lift := O4PeriodicTangent.physicalLift q

private theorem component_smooth (h : DataTower q) (i : Fin (q+2)) :
    ContDiff ℝ ∞ (fun y : Space q => lift q h y i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp
    (O4PeriodicTangent.physicalLift_smooth q h)

private def partial (h : DataTower q) (i j : Fin (q+2)) (x : Space q) : ℝ :=
  fderiv ℝ (fun y : Space q => lift q h y i) x
    (EuclideanSpace.single j (1:ℝ))

private theorem partial_eq (h : DataTower q) (i j : Fin (q+2)) (x : Space q) :
    Periodic.coordinateDerivative (fun z => (decodeTower q h).val z i)
      j (Periodic.quotientPoint x) = partial q h i j x :=
  coordinateDerivative_lift q _ (component_smooth q h i) j x

private theorem partial_trace_zero (h : DataTower q) (x : Space q) :
    ∑ j : Fin (q+2), partial q h j j x = 0 := by
  simp_rw [← partial_eq q h]
  exact (decodeTower q h).property.2.1 (Periodic.quotientPoint x)

private theorem basis_sum (v : Space q) :
    (∑ j : Fin (q+2), (v j) • EuclideanSpace.single j (1:ℝ)) = v := by
  ext i
  change (EuclideanSpace.proj (𝕜:=ℝ) i)
    (∑ j : Fin (q+2), (v j) • EuclideanSpace.single j (1:ℝ)) = v i
  rw [map_sum]
  simp [map_smul,EuclideanSpace.single_apply,smul_eq_mul,Finset.sum_ite_eq']

private theorem sum_direction (h k : DataTower q) (x : Space q) (i : Fin (q+2)) :
    (∑ j : Fin (q+2), lift q h x j * partial q k i j x) =
      (fderiv ℝ (lift q k) x (lift q h x)) i := by
  let L := fderiv ℝ (fun y : Space q => lift q k y i) x
  have he : L = (EuclideanSpace.proj (𝕜:=ℝ) i).comp (fderiv ℝ (lift q k) x) := by
    change fderiv ℝ ((EuclideanSpace.proj (𝕜:=ℝ) i) ∘ lift q k) x = _
    rw [fderiv_comp x (EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt
      ((O4PeriodicTangent.physicalLift_smooth q k).differentiable (by simp) x),
      ContinuousLinearMap.fderiv]
  calc
    _ = L (∑ j : Fin (q+2), (lift q h x j) • EuclideanSpace.single j (1:ℝ)) := by
      rw [map_sum]
      simp only [partial,L,map_smul,smul_eq_mul]
    _ = _ := by rw [basis_sum,he]; rfl

/-- Differentiate the literal antisymmetric tensor by the ordinary
product rule in the actual Euclidean lift. -/
private theorem tensor_partial (h k : DataTower q)
    (x : Space q) (j i : Fin (q+2)) :
    Periodic.coordinateDerivative
      (fun y => (decodeTower q h).val y j*(decodeTower q k).val y i-
        (decodeTower q k).val y j*(decodeTower q h).val y i)
      j (Periodic.quotientPoint x) =
      lift q h x j*partial q k i j x+lift q k x i*partial q h j j x-
        (lift q k x j*partial q h i j x+lift q h x i*partial q k j j x) := by
  have hc := (((component_smooth q h j).mul (component_smooth q k i)).sub
    ((component_smooth q k j).mul (component_smooth q h i)))
  rw [coordinateDerivative_lift q _ hc]
  change fderiv ℝ (fun y : Space q =>
    lift q h y j*lift q k y i-lift q k y j*lift q h y i) x
    (EuclideanSpace.single j (1:ℝ)) = _
  have dh (l : Fin (q+2)) := (component_smooth q h l).differentiableAt (by simp)
  have dk (l : Fin (q+2)) := (component_smooth q k l).differentiableAt (by simp)
  rw [fderiv_fun_sub ((dh j).mul (dk i)) ((dk j).mul (dh i)),
    fderiv_fun_mul (dh j) (dk i),fderiv_fun_mul (dk j) (dh i)]
  simp [partial,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]

/-- The native Fourier bracket is precisely the physical vector-field
Lie bracket, with the frozen sign convention. Neither projection nor
an abstract bracket on the critical Hilbert completion is substituted. -/
theorem GGH_PERIODIC_PHYSICAL_BRACKET_IDENTITY (h k : DataTower q) :
    lift q (bracket q h k) = VectorField.lieBracket ℝ (lift q h) (lift q k) := by
  funext x
  ext i
  rw [bracket_lift_divergence]
  simp_rw [tensor_partial q h k x]
  calc
    _ = (∑ j : Fin (q+2), lift q h x j*partial q k i j x) -
        (∑ j : Fin (q+2), lift q k x j*partial q h i j x) +
        lift q k x i*(∑ j : Fin (q+2), partial q h j j x) -
        lift q h x i*(∑ j : Fin (q+2), partial q k j j x) := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
      ring
    _ = _ := by
      rw [partial_trace_zero,partial_trace_zero,mul_zero,mul_zero,add_zero,sub_zero,
        sum_direction,sum_direction]
      rfl

/-- Only the native Fréchet continuity of the constructed bracket
remains for the physical bracket structure of the tangent module. -/
def calibratedBracket
    (hc : Continuous (fun p : DataTower q × DataTower q => bracket q p.1 p.2)) :
    O4PeriodicTangent.PhysicalBracket q where
  bracket := bracket q
  physical := GGH_PERIODIC_PHYSICAL_BRACKET_IDENTITY q
  continuous := hc

#check @GGH_PERIODIC_PHYSICAL_BRACKET_CONSTRAINT
#check @bracketData_coeff
#check @bracketData_eval
#check @bracket_lift_divergence
#check @GGH_PERIODIC_PHYSICAL_BRACKET_IDENTITY
#check @calibratedBracket

end
end AttackOnStokes.Bridges.O4PeriodicLieCore
