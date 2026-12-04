import Spine.Bridges.O2PeriodicMixedShift
import Spine.Bridges.O3PeriodicVectorProduct
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# O2: native Fourier convection readout

Reuse the O3 scalar periodic product HasSum on actual L² fields.
Contract one input against the real angular wave vector and read out
the other component. The product only needs L¹ membership, not L²
membership of the product or a smooth weak trajectory.

Assemble the finite-dimensional vector HasSum and prove absolute
summability at each fixed output. The native weak divergence permits
replacement of the output derivative by the advected input derivative.

This is candidate source; the O3 product dependencies also require
their matching native work checks. The full mixed-work skew
reindexing and all-high depletion are not asserted here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.O2PeriodicConvectionReadout

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate Topology
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticCalibration O2PeriodicKineticDecay
open O2PeriodicModalTests O2PeriodicModalIntegrability O2PeriodicScalarMomentum
open O2PeriodicMixedShift

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev Scalar (d : ℕ) := O3PeriodicProductReadout.Scalar d
private abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

def realWave (d : ℕ) (k : Lattice d) : Vec d :=
  (2 * Real.pi : ℝ) • latticeVector d k

theorem realWave_norm (d : ℕ) (k : Lattice d) :
    ‖realWave d k‖=waveRadius d k := by
  unfold realWave waveRadius
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]

theorem modeWave_complexify (d : ℕ) (k : Lattice d) :
    modeWave d k=complexify d (realWave d k) := by
  ext i <;> simp [modeWave,realWave,angular,complexify_coordinate,latticeVector,
    PiLp.smul_apply,smul_eq_mul] <;> push_cast <;> ring

theorem modeWave_norm (d : ℕ) (k : Lattice d) :
    ‖modeWave d k‖=waveRadius d k := by
  rw [modeWave_complexify,complexify_norm,realWave_norm]

private def contract (d : ℕ) (k : Lattice d) : Vec d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (realWave d k))

def contractField (d : ℕ) (k : Lattice d) (u : Field (periodic d)) : Scalar d :=
  (contract d k).compLp u

theorem contractField_ae (d : ℕ) (k : Lattice d) (u : Field (periodic d)) :
    (fun x => contractField d k u x) =ᵐ[volume]
      (fun x => (⟪realWave d k,u x⟫_ℝ : ℂ)) :=
  (contract d k).coeFn_compLp u

/-- The angular contraction commutes with the actual Fourier readout. -/
theorem contractField_coeff (d : ℕ) (k j : Lattice d) (u : Field (periodic d)) :
    UnitAddTorus.mFourierCoeff (contractField d k u) j =
      ⟪modeWave d k,torusFourier d u j⟫_ℂ := by
  let L : CVec d →L[ℂ] ℂ := innerSL ℂ (modeWave d k)
  change (∫ x,UnitAddTorus.mFourier (-j) x • contractField d k u x) =
    L (∫ x,UnitAddTorus.mFourier (-j) x • complexify d (u x)
      ∂(periodic d).μ)
  rw [← L.integral_comp_comm (fourier_integrable d u j)]
  apply integral_congr_ae
  filter_upwards [contractField_ae d k u] with x hx
  rw [hx,map_smul]
  change _ = UnitAddTorus.mFourier (-j) x • ⟪modeWave d k,complexify d (u x)⟫_ℂ
  rw [modeWave_complexify,complexify_inner]

/-- Fixed physical output, with the negative convection sign. -/
def forceTerm (d : ℕ) (u : Field (periodic d)) (k j : Lattice d) : CVec d :=
  (-Complex.I * ⟪modeWave d k,torusFourier d u j⟫_ℂ) • torusFourier d u (k-j)

theorem product_readout_component (d : ℕ) (u : Field (periodic d))
    (k : Lattice d) (i : Fin d) :
    (-Complex.I)*UnitAddTorus.mFourierCoeff
      (fun x => contractField d k u x * O3PeriodicVectorProduct.coordinate d u i x) k =
      (convForce d u k) i := by
  let L : CVec d →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) i
  change _ = L ((-Complex.I) •
    (∫ x,forceDensity d k x (u x) ∂(periodic d).μ))
  rw [map_smul,smul_eq_mul,← L.integral_comp_comm (forceDensity_integrable d u k)]
  congr 1
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [contractField_ae d k u,
    O3PeriodicVectorProduct.coordinate_ae d u i] with x hx hy
  rw [hx,hy]
  change UnitAddTorus.mFourier (-k) x •
      ((⟪realWave d k,u x⟫_ℝ : ℂ)*(u x i : ℂ)) =
    (forceDensity d k x (u x)) i
  simp [forceDensity,character,realWave,PiLp.smul_apply,complexify_coordinate,
    smul_eq_mul,Complex.ofReal_mul]

theorem force_component_hasSum (d : ℕ) (u : Field (periodic d))
    (k : Lattice d) (i : Fin d) :
    HasSum (fun j => (forceTerm d u k j) i) ((convForce d u k) i) := by
  have H := (O3PeriodicProductReadout.product_hasSum
    (contractField d k u) (O3PeriodicVectorProduct.coordinate d u i) k).mul_left (-Complex.I)
  rw [product_readout_component] at H
  apply HasSum.congr_fun H
  intro j
  rw [contractField_coeff,O3PeriodicVectorProduct.coordinate_coeff]
  simp [forceTerm,PiLp.smul_apply,smul_eq_mul,mul_assoc]

/-- Exact vector-valued L²×L² Fourier product readout. In finite
dimension, the scalar coordinate HasSums assemble continuously. -/
theorem force_hasSum (d : ℕ) (u : Field (periodic d)) (k : Lattice d) :
    HasSum (forceTerm d u k) (convForce d u k) := by
  have H : HasSum (fun j => fun i : Fin d => (forceTerm d u k j) i)
      (fun i : Fin d => (convForce d u k) i) :=
    Pi.hasSum.mpr (force_component_hasSum d u k)
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap
  have K := H.map L L.continuous
  simpa [L,Function.comp_def] using K

theorem forceTerm_bound (d : ℕ) (u : Field (periodic d)) (k j : Lattice d) :
    ‖forceTerm d u k j‖ ≤ waveRadius d k *
      (‖torusFourier d u j‖*‖torusFourier d u (k-j)‖) := by
  unfold forceTerm
  rw [norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul]
  have H := norm_inner_le_norm (modeWave d k) (torusFourier d u j)
  rw [modeWave_norm] at H
  calc
    _ ≤ (waveRadius d k*‖torusFourier d u j‖)*‖torusFourier d u (k-j)‖ :=
      mul_le_mul_of_nonneg_right H (norm_nonneg _)
    _ = _ := by ring

/-- Absolute summability at each output follows from genuine physical
Parseval. No sum of the unweighted cubic work over all outputs is
asserted. -/
theorem forceTerm_abs_summable (d : ℕ) (u : Field (periodic d)) (k : Lattice d) :
    Summable (fun j => ‖forceTerm d u k j‖) := by
  classical
  apply summable_of_sum_le (c:=waveRadius d k*‖u‖^2)
    (fun j => norm_nonneg _)
  intro F
  have H (j : Lattice d) :
      ‖forceTerm d u k j‖ ≤ (waveRadius d k/2)*
        (‖torusFourier d u j‖^2+‖torusFourier d u (k-j)‖^2) := by
    have B : ‖torusFourier d u j‖*‖torusFourier d u (k-j)‖ ≤
        (‖torusFourier d u j‖^2+‖torusFourier d u (k-j)‖^2)/2 := by
      nlinarith only [sq_nonneg (‖torusFourier d u j‖-‖torusFourier d u (k-j)‖)]
    exact (forceTerm_bound d u k j).trans
      ((mul_le_mul_of_nonneg_left B (waveRadius_nonneg d k)).trans_eq (by ring))
  exact (finite_two_slots F (fun j => ‖torusFourier d u j‖^2)
    (vector_parseval d u) (fun j => sq_nonneg _) (div_nonneg (waveRadius_nonneg d k) (by norm_num))
    (Function.Embedding.refl _) (shiftReverse d k) (fun j => ‖forceTerm d u k j‖)
    (fun j _ => H j)).trans_eq (by ring)

/-- Additivity of the actual angular wave vector. -/
theorem modeWave_sub (d : ℕ) (k j : Lattice d) :
    modeWave d (k-j)=modeWave d k-modeWave d j := by
  ext i <;> simp [modeWave,angular,Int.cast_sub] <;> push_cast <;> ring

/-- The original weak divergence removes the advecting frequency
from the conservative output symbol. -/
theorem forceTerm_advective {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) {t : ℝ} (ht : 0 ≤ t) (k j : Lattice d) :
    forceTerm d (p.1 t) k j =
      (-Complex.I * ⟪modeWave d (k-j),torusFourier d (p.1 t) j⟫_ℂ) •
        torusFourier d (p.1 t) (k-j) := by
  have H : ⟪modeWave d j,torusFourier d (p.1 t) j⟫_ℂ=0 := by
    rw [wave_inner]
    exact path_transverse p ht j
  unfold forceTerm
  rw [modeWave_sub,inner_sub_left,H,sub_zero]

theorem forceTerm_advective_bound {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) {t : ℝ} (ht : 0 ≤ t) (k j : Lattice d) :
    ‖forceTerm d (p.1 t) k j‖ ≤ waveRadius d (k-j)*
      (‖torusFourier d (p.1 t) j‖*‖torusFourier d (p.1 t) (k-j)‖) := by
  rw [forceTerm_advective p ht k j,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul]
  have H := norm_inner_le_norm (modeWave d (k-j)) (torusFourier d (p.1 t) j)
  rw [modeWave_norm] at H
  exact (mul_le_mul_of_nonneg_right H (norm_nonneg _)).trans_eq (by ring)

#check @force_hasSum
#check @forceTerm_abs_summable
#check @forceTerm_advective_bound

end
end AttackOnStokes.Bridges.O2PeriodicConvectionReadout
