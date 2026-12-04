import Spine.Bridges.O5_FourierDissipation
import Spine.Bridges.O5_PhysicalChargeMeasurability
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # O5 periodic Fourier gradient synthesis

This module uses the actual normalized product Haar model, the scalar
Hilbert Fourier basis of mathlib, and the original MMSM torusSq.

Finiteness of torusSq d 2 makes each derivative component square
summable. Inverse synthesis is by the actual Hilbert basis, and
conjugation symmetry shows that the synthesized derivative is real.
The finite vector assembly realizes exactly every target coefficient.

The remaining native test calibration is separate: identify the
Fourier relation with the original weakGradient on all native tests.
No independent Sobolev norm or new physical model is introduced.
Source candidate only; native verification is pending.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators ComplexConjugate
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

abbrev TorusScalarEnergy (d : ℕ) := Lp ℂ 2 (periodic d).μ
abbrev TorusMode (d : ℕ) := Fin d → ℤ

local instance periodicProbability (d : ℕ) : IsProbabilityMeasure (periodic d).μ := by
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin d =>
    (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))))
  infer_instance

def periodicScalarCoeff (d : ℕ) (u : TorusScalarEnergy d) (k : TorusMode d) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) x * u x ∂(periodic d).μ

private theorem periodicScalarCoeff_repr (d : ℕ) (u : TorusScalarEnergy d)
    (k : TorusMode d) :
    (UnitAddTorus.mFourierBasis (d:=Fin d)).repr u k =
      periodicScalarCoeff d u k := by
  simpa only [periodicScalarCoeff,UnitAddTorus.mFourierCoeff,smul_eq_mul] using
    (UnitAddTorus.mFourierBasis_repr u k)

theorem periodicScalarCoeff_injective (d : ℕ) :
    Function.Injective (periodicScalarCoeff d) := by
  intro u v h
  apply (UnitAddTorus.mFourierBasis (d:=Fin d)).repr.injective
  apply lp.ext
  funext k
  rw [periodicScalarCoeff_repr,periodicScalarCoeff_repr,h]

/-- Inverse synthesis in the actual scalar Hilbert Fourier basis. -/
def periodicScalarSynthesis (d : ℕ) (b : TorusMode d → ℂ)
    (hb : Summable (fun k => ‖b k‖^2)) : TorusScalarEnergy d :=
  (UnitAddTorus.mFourierBasis (d:=Fin d)).repr.symm
    ⟨b,memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hb)⟩

theorem periodicScalarSynthesis_spec (d : ℕ) (b : TorusMode d → ℂ)
    (hb : Summable (fun k => ‖b k‖^2)) (k : TorusMode d) :
    periodicScalarCoeff d (periodicScalarSynthesis d b hb) k = b k := by
  rw [← periodicScalarCoeff_repr]
  unfold periodicScalarSynthesis
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Scalar component of the original complexified real velocity. -/
def periodicComponent (d : ℕ) (u : Field (periodic d)) (i : Fin d) :
    TorusScalarEnergy d :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)).compLp u

private theorem periodicComponent_ae (d : ℕ) (u : Field (periodic d)) (i : Fin d) :
    ∀ᵐ x ∂(periodic d).μ, periodicComponent d u i x = (u x i : ℂ) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)).coeFn_compLp u

/-- The basis coefficient is exactly the corresponding component of
the original vector Fourier integral. -/
theorem periodicComponent_coeff (d : ℕ) (u : Field (periodic d))
    (i : Fin d) (k : TorusMode d) :
    periodicScalarCoeff d (periodicComponent d u i) k =
      torusFourier d u k i := by
  let L : CVec d →L[ℂ] ℂ := EuclideanSpace.proj i
  let F (x : UnitAddTorus (Fin d)) : CVec d :=
    UnitAddTorus.mFourier (-k) x • complexify d (u x)
  have hu : Integrable (fun x => u x) (periodic d).μ :=
    memLp_one_iff_integrable.mp (u.memLp.mono_exponent (by norm_num))
  have hF : Integrable F (periodic d).μ := by
    apply hu.norm.mono'
    · exact (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul
        ((complexify d).continuous.comp_aestronglyMeasurable u.aestronglyMeasurable)
    · apply Eventually.of_forall
      intro x
      have hk := (UnitAddTorus.mFourier (-k)).norm_coe_le_norm x
      rw [UnitAddTorus.mFourier_norm] at hk
      change ‖UnitAddTorus.mFourier (-k) x • complexify d (u x)‖ ≤ ‖u x‖
      rw [norm_smul,complexify_norm_eq]
      exact mul_le_of_le_one_left (norm_nonneg _) hk
  unfold periodicScalarCoeff torusFourier
  change (∫ x, UnitAddTorus.mFourier (-k) x * periodicComponent d u i x
    ∂(periodic d).μ) = L (∫ x, F x ∂(periodic d).μ)
  rw [← L.integral_comp_comm hF]
  apply integral_congr_ae
  filter_upwards [periodicComponent_ae d u i] with x hx
  simp [F,L,hx,complexify_coordinate,smul_eq_mul]

def periodicConj (d : ℕ) (u : TorusScalarEnergy d) : TorusScalarEnergy d :=
  Complex.conjLIE.toContinuousLinearMap.compLp u

theorem periodicScalarCoeff_conj (d : ℕ) (u : TorusScalarEnergy d)
    (k : TorusMode d) :
    periodicScalarCoeff d (periodicConj d u) k =
      conj (periodicScalarCoeff d u (-k)) := by
  unfold periodicScalarCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [Complex.conjLIE.toContinuousLinearMap.coeFn_compLp u] with x hx
  change periodicConj d u x = conj (u x) at hx
  rw [hx,map_mul,neg_neg,UnitAddTorus.mFourier_neg]

private theorem periodicComponent_conj (d : ℕ) (u : Field (periodic d)) (i : Fin d) :
    periodicConj d (periodicComponent d u i) = periodicComponent d u i := by
  apply Lp.ext
  filter_upwards [Complex.conjLIE.toContinuousLinearMap.coeFn_compLp
    (periodicComponent d u i),periodicComponent_ae d u i] with x hx hy
  change periodicConj d (periodicComponent d u i) x =
    conj (periodicComponent d u i x) at hx
  rw [hx,hy,Complex.conj_ofReal]

theorem torusFourier_coordinate_conj (d : ℕ) (u : Field (periodic d))
    (i : Fin d) (k : TorusMode d) :
    conj (torusFourier d u (-k) i) = torusFourier d u k i := by
  rw [← periodicComponent_coeff,← periodicComponent_coeff,
    ← periodicScalarCoeff_conj,periodicComponent_conj]

theorem torusFourier_injective (d : ℕ) :
    Function.Injective (torusFourier d) := by
  intro u v h
  have hc (i : Fin d) : periodicComponent d u i = periodicComponent d v i := by
    apply periodicScalarCoeff_injective d
    funext k
    rw [periodicComponent_coeff,periodicComponent_coeff,h]
  have ha (i : Fin d) : ∀ᵐ x ∂(periodic d).μ, u x i = v x i := by
    filter_upwards [periodicComponent_ae d u i,periodicComponent_ae d v i] with x hx hy
    exact_mod_cast (hx.symm.trans ((congrArg (fun w : TorusScalarEnergy d => w x)
      (hc i)).trans hy))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact PiLp.ext hx

def periodicDerivativeCoeff (d : ℕ) (j i : Fin d)
    (u : Field (periodic d)) (k : TorusMode d) : ℂ :=
  derivativeSymbol d j (latticeVector d k) * torusFourier d u k i

private theorem latticeVector_zero' (d : ℕ) :
    latticeVector d (0 : TorusMode d) = 0 := by
  apply PiLp.ext
  intro i
  simp [latticeVector]

/-- Each complex derivative component is square summable, with its
actual ENNReal spectral energy bounded by the original torusSq. -/
theorem periodicDerivativeCoeff_summable (d : ℕ) (j i : Fin d)
    (u : Field (periodic d)) (h : torusSq d 2 u < ⊤) :
    Summable (fun k => ‖periodicDerivativeCoeff d j i u k‖^2) := by
  have he : (∑' k, ENNReal.ofReal (‖periodicDerivativeCoeff d j i u k‖^2)) ≤
      torusSq d 2 u := by
    unfold torusSq
    apply ENNReal.tsum_le_tsum
    intro k
    by_cases hk : k = 0
    · subst k
      simp [periodicDerivativeCoeff,latticeVector_zero',derivativeSymbol_zero]
    · rw [if_neg hk,← derivativeSymbol_norm_sum]
      apply ENNReal.ofReal_le_ofReal
      let z := derivativeSymbol d j (latticeVector d k) • torusFourier d u k
      have h1 : ‖periodicDerivativeCoeff d j i u k‖^2 ≤ ‖z‖^2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ) z]
        change ‖z i‖^2 ≤ ∑ l : Fin d, ‖z l‖^2
        exact Finset.single_le_sum (fun l _ => sq_nonneg ‖z l‖) (Finset.mem_univ i)
      exact h1.trans (Finset.single_le_sum (fun l _ => sq_nonneg
        ‖derivativeSymbol d l (latticeVector d k) • torusFourier d u k‖)
        (Finset.mem_univ j))
  have H := ENNReal.summable_toReal (ne_of_lt (he.trans_lt h))
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using H

theorem periodicDerivativeCoeff_conj (d : ℕ) (j i : Fin d)
    (u : Field (periodic d)) (k : TorusMode d) :
    conj (periodicDerivativeCoeff d j i u (-k)) =
      periodicDerivativeCoeff d j i u k := by
  unfold periodicDerivativeCoeff
  rw [map_mul,torusFourier_coordinate_conj]
  congr 1
  simp [derivativeSymbol,latticeVector,Complex.conj_I]
  <;> ring

def periodicDerivativeScalar (d : ℕ) (j i : Fin d)
    (u : Field (periodic d)) (h : torusSq d 2 u < ⊤) : TorusScalarEnergy d :=
  periodicScalarSynthesis d (periodicDerivativeCoeff d j i u)
    (periodicDerivativeCoeff_summable d j i u h)

theorem periodicDerivativeScalar_spec (d : ℕ) (j i : Fin d)
    (u : Field (periodic d)) (h : torusSq d 2 u < ⊤) (k : TorusMode d) :
    periodicScalarCoeff d (periodicDerivativeScalar d j i u h) k =
      periodicDerivativeCoeff d j i u k :=
  periodicScalarSynthesis_spec _ _ _ _

/-- Conjugate symmetry of the spectrum forces the actual inverse
synthesis to be real, not merely its formal Fourier coefficients. -/
theorem periodicDerivativeScalar_real (d : ℕ) (j i : Fin d)
    (u : Field (periodic d)) (h : torusSq d 2 u < ⊤) :
    periodicConj d (periodicDerivativeScalar d j i u h) =
      periodicDerivativeScalar d j i u h := by
  apply periodicScalarCoeff_injective d
  funext k
  rw [periodicScalarCoeff_conj,periodicDerivativeScalar_spec,
    periodicDerivativeScalar_spec,periodicDerivativeCoeff_conj]

private def periodicCoordinateInjection (d : ℕ) (i : Fin d) :
    ℝ →L[ℝ] Vec d :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)

/-- Assemble the original real L² velocity components. -/
def periodicDerivativeReal (d : ℕ) (j : Fin d)
    (u : Field (periodic d)) (h : torusSq d 2 u < ⊤) : Field (periodic d) :=
  ∑ i : Fin d, (periodicCoordinateInjection d i).compLp
    (Complex.reCLM.compLp (periodicDerivativeScalar d j i u h))

private theorem periodicDerivativeReal_component (d : ℕ) (j i : Fin d)
    (u : Field (periodic d)) (h : torusSq d 2 u < ⊤) :
    periodicComponent d (periodicDerivativeReal d j u h) i =
      periodicDerivativeScalar d j i u h := by
  let W := fun l : Fin d => periodicDerivativeScalar d j l u h
  let V := fun l : Fin d => (periodicCoordinateInjection d l).compLp
    (Complex.reCLM.compLp (W l))
  have hV (l : Fin d) : ∀ᵐ x ∂(periodic d).μ,
      V l x = (W l x).re • EuclideanSpace.single l (1:ℝ) := by
    filter_upwards [(periodicCoordinateInjection d l).coeFn_compLp
      (Complex.reCLM.compLp (W l)),Complex.reCLM.coeFn_compLp (W l)]
      with x hx hy
    change V l x = _ at hx
    rw [hx,hy]
    rfl
  have hreal : ∀ᵐ x ∂(periodic d).μ, conj (W i x) = W i x := by
    have H := Complex.conjLIE.toContinuousLinearMap.coeFn_compLp (W i)
    change ∀ᵐ x ∂(periodic d).μ, periodicConj d (W i) x = conj (W i x) at H
    rw [periodicDerivativeScalar_real d j i u h] at H
    exact H.mono fun _ hx => hx.symm
  apply Lp.ext
  filter_upwards [periodicComponent_ae d (periodicDerivativeReal d j u h) i,
    Lp.coeFn_fun_finsetSum Finset.univ V,ae_all_iff.mpr hV,hreal]
    with x hx hsum hcoord hr
  have hi : periodicDerivativeReal d j u h x i = (W i x).re := by
    change (∑ l : Fin d,V l) x i = _
    rw [hsum]
    simp only [Finset.sum_apply]
    change (∑ l : Fin d,(V l x) i) = _
    simp [hcoord,EuclideanSpace.single_apply,PiLp.smul_apply]
  rw [hx,hi]
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hr
    simp only [Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

theorem periodicDerivativeReal_spec (d : ℕ) (j : Fin d)
    (u : Field (periodic d)) (h : torusSq d 2 u < ⊤) (k : TorusMode d) :
    torusFourier d (periodicDerivativeReal d j u h) k =
      derivativeSymbol d j (latticeVector d k) • torusFourier d u k := by
  apply PiLp.ext
  intro i
  rw [← periodicComponent_coeff,periodicDerivativeReal_component,
    periodicDerivativeScalar_spec]
  rfl

/-- Exact real periodic spectral realization, including uniqueness
and the entire order-one energy. The weak-test identification is
not inferred from a spectral name. -/
theorem GGH_PERIODIC_SPECTRAL_GRADIENT_REALISATION (d : ℕ)
    (u : Field (periodic d)) :
    torusSq d 2 u < ⊤ ↔
      ∃! g : Fin d → Field (periodic d),
        ∀ j k, torusFourier d (g j) k =
          derivativeSymbol d j (latticeVector d k) • torusFourier d u k := by
  constructor
  · intro h
    refine ⟨fun j => periodicDerivativeReal d j u h,
      fun j k => periodicDerivativeReal_spec d j u h k,?_⟩
    intro g hg
    funext j
    apply torusFourier_injective d
    funext k
    rw [hg,periodicDerivativeReal_spec]
  · rintro ⟨g,hg,_⟩
    rw [torusSq_eq_gradient_energy d u g hg]
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

/-- The missing periodic test adapter has exactly the original
physical weakGradient as its left side and the actual Fourier
derivative identity as its right side. -/
def PeriodicWeakGradientCalibration (d : ℕ) : Prop :=
  ∀ (u : Field (periodic d)) (g : Fin d → Field (periodic d)),
    weakGradient (periodic d) (fun x => u x) (fun j x => g j x) ↔
      ∀ j k, torusFourier d (g j) k =
        derivativeSymbol d j (latticeVector d k) • torusFourier d u k

theorem GGH_PERIODIC_GRADIENT_REALISATION_OF_CALIBRATION
    (d : ℕ) (A : PeriodicWeakGradientCalibration d)
    (u : Field (periodic d)) :
    torusSq d 2 u < ⊤ ↔
      ∃! g : Fin d → Field (periodic d),
        weakGradient (periodic d) (fun x => u x) (fun j x => g j x) := by
  simpa only [A] using GGH_PERIODIC_SPECTRAL_GRADIENT_REALISATION d u

#check @periodicScalarSynthesis_spec
#check @periodicDerivativeCoeff_summable
#check @periodicDerivativeScalar_real
#check @periodicDerivativeReal_spec
#check @GGH_PERIODIC_SPECTRAL_GRADIENT_REALISATION
#check @GGH_PERIODIC_GRADIENT_REALISATION_OF_CALIBRATION

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
