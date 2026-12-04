import Spine.Bridges.O2PeriodicModalDuhamel
import Spine.Bridges.O2PeriodicTriadSwap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# O2: exact finite-triad signed evolution

Use a real continuous bilinear map for the advective Fourier
symbol, and the real Hilbert energy pairing. Differentiating the
three absolutely continuous modal primitives retains their signs.
The viscous damping is the sum of the three modal damping rates.
The replacement terms use the actual projected nonlinear forcing.

The weighted integrating-factor identity below is at the original
physical trace endpoints. The all-cap inherited-term bound and
signed quartic memory summation are derived on paper in
endpoints/O2_SIGNED_TRIAD_MEMORY.md, not asserted here.
Uncompiled source preparation.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicTriadEvolution

open MeasureTheory Set Filter Function
open scoped ENNReal Interval ContDiff Topology InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicModalTests O2PeriodicModalIntegrability
open O2PeriodicConvectionReadout O2PeriodicVectorMomentum
open O2PeriodicModalDuhamel O2PeriodicTriadSwap

noncomputable section

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real trilinear energy-transfer evaluation. -/
def cubic (B : E →L[ℝ] E →L[ℝ] E) (x y z : E) : ℝ :=
  2*⟪B x y,z⟫_ℝ

def replacement (B : E →L[ℝ] E →L[ℝ] E)
    (x y z X Y Z : E) : ℝ :=
  cubic B X y z+cubic B x Y z+cubic B x y Z

/-- Product rule for the three amplitude slots. -/
theorem cubic_derivative (B : E →L[ℝ] E →L[ℝ] E)
    {x y z : ℝ → E} {X Y Z : E} {t : ℝ}
    (hx : HasDerivAt x X t) (hy : HasDerivAt y Y t)
    (hz : HasDerivAt z Z t) :
    HasDerivAt (fun r => cubic B (x r) (y r) (z r))
      (replacement B (x t) (y t) (z t) X Y Z) t := by
  have H := (B.hasFDerivAt.comp_hasDerivAt hx).clm_apply hy
  change HasDerivAt (fun r => B (x r) (y r))
    (B X (y t)+B (x t) Y) t at H
  have K := (H.inner ℝ hz).const_mul 2
  apply K.congr_deriv
  unfold cubic replacement
  rw [inner_add_left]
  ring

theorem cubic_ac (B : E →L[ℝ] E →L[ℝ] E)
    {x y z : ℝ → E} {T : ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hz : AbsolutelyContinuousOnInterval z 0 T) :
    AbsolutelyContinuousOnInterval (fun r => cubic B (x r) (y r) (z r)) 0 T := by
  have H := StokesBand.ac_bilinear (innerSL ℝ)
    (StokesBand.ac_bilinear B hx hy) hz
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => (2:ℝ)) 0 T :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval
  exact StokesBand.ac_bilinear (ContinuousLinearMap.mul ℝ ℝ) hc H

/-- All three scalar damping rates enter with the same sign. No
normalization by a possibly vanishing amplitude is needed. -/
theorem damped_cubic_derivative (B : E →L[ℝ] E →L[ℝ] E)
    {x y z : ℝ → E} {X Y Z : E} {t cx cy cz : ℝ}
    (hx : HasDerivAt x (X-cx • x t) t)
    (hy : HasDerivAt y (Y-cy • y t) t)
    (hz : HasDerivAt z (Z-cz • z t) t) :
    HasDerivAt (fun r => cubic B (x r) (y r) (z r))
      (replacement B (x t) (y t) (z t) X Y Z-
        (cx+cy+cz)*cubic B (x t) (y t) (z t)) t := by
  apply (cubic_derivative B hx hy hz).congr_deriv
  unfold replacement cubic
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

end Algebra

/-- The conservative negative-convection symbol, real bilinear on
complex velocity coefficients. The Leray projection is applied
to the forcing slots, not inserted into this unprojected pairing. -/
def nativeSymbol (d : ℕ) (k : Lattice d) :
    CVec d →L[ℝ] CVec d →L[ℝ] CVec d :=
  (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] CVec d →L[ℝ] CVec d).comp
    ((ContinuousLinearMap.lsmul ℝ ℂ (-Complex.I) : ℂ →L[ℝ] ℂ).comp
      ((innerSL ℂ (modeWave d k)).restrictScalars ℝ))

theorem nativeSymbol_apply (d : ℕ) (k : Lattice d) (x y : CVec d) :
    nativeSymbol d k x y=(-Complex.I*⟪modeWave d k,x⟫_ℂ) • y := by
  simp [nativeSymbol,ContinuousLinearMap.lsmul_apply,smul_eq_mul]

theorem cubic_native (d : ℕ) (u : Field (periodic d)) (x : Pair d) :
    cubic (nativeSymbol d x.1) (torusFourier d u x.2)
      (torusFourier d u (x.1-x.2)) (torusFourier d u x.1) =
        transfer d u x := by
  unfold cubic transfer forceTerm
  rw [nativeSymbol_apply]

variable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}

def triadRate (d : ℕ) (ν : ℝ) (x : Pair d) : ℝ :=
  decayRate d ν x.2+decayRate d ν (x.1-x.2)+decayRate d ν x.1

def quarticSupply (p : LHPath (periodic d) ν a)
    (x : Pair d) (t : ℝ) : ℝ :=
  replacement (nativeSymbol d x.1)
    (torusFourier d (p.1 t) x.2)
    (torusFourier d (p.1 t) (x.1-x.2))
    (torusFourier d (p.1 t) x.1)
    (projectedForce p x.2 t)
    (projectedForce p (x.1-x.2) t)
    (projectedForce p x.1 t)

def modalPrimitive (p : LHPath (periodic d) ν a)
    (k : Lattice d) (t : ℝ) : CVec d :=
  torusFourier d a k + ∫ r in 0..t,modalRHS d ν p.1 k r

/-- The three original physical coefficients share a common slab.
Their cubic primitive agrees with the signed transfer at every
trace on it; the derivative identity is almost everywhere. -/
theorem native_triad_primitive (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (x : Pair d) {T : ℝ} (hT : 0 < T) :
    ∃ y : ℝ → ℝ, AbsolutelyContinuousOnInterval y 0 T ∧
      EqOn (fun t => transfer d (p.1 t) x) y (Icc 0 T) ∧
      ∀ᵐ r, r ∈ Icc 0 T →
        HasDerivAt y (quarticSupply p x r-triadRate d ν x*y r) r := by
  let z := modalPrimitive p
  let B := nativeSymbol d x.1
  let i := x.2
  let j := x.1-x.2
  let k := x.1
  have H (h : Lattice d) :
      AbsolutelyContinuousOnInterval (z h) 0 T ∧
        EqOn (fun t => torusFourier d (p.1 t) h) (z h) (Icc 0 T) ∧
        ∀ᵐ r, r ∈ Icc 0 T →
          HasDerivAt (z h) (projectedForce p h r-decayRate d ν h • z h r) r := by
    obtain ⟨hac,he,hd⟩ := native_modal_primitive p hν h hT
    change EqOn (fun t => torusFourier d (p.1 t) h) (z h) (Icc 0 T) at he
    refine ⟨hac,he,?_⟩
    filter_upwards [hd] with r hdr hr
    have H' := hdr hr
    change HasDerivAt (z h) (modalRHS d ν p.1 h r) r at H'
    simpa only [modalRHS,projectedForce,decayRate,he hr] using H'
  obtain ⟨hi,ei,di⟩ := H i
  obtain ⟨hj,ej,dj⟩ := H j
  obtain ⟨hk,ek,dk⟩ := H k
  let y (t : ℝ) := cubic B (z i t) (z j t) (z k t)
  refine ⟨y,cubic_ac B hi hj hk,?_,?_⟩
  · intro r hr
    dsimp only [y]
    rw [← ei hr,← ej hr,← ek hr]
    exact (cubic_native d (p.1 r) x).symm
  · filter_upwards [di,dj,dk] with r hir hjr hkr hr
    have D := damped_cubic_derivative B (hir hr) (hjr hr) (hkr hr)
    change HasDerivAt y
      (replacement B (z i r) (z j r) (z k r)
        (projectedForce p i r) (projectedForce p j r) (projectedForce p k r)-
        (decayRate d ν i+decayRate d ν j+decayRate d ν k)*y r) r at D
    apply D.congr_deriv
    rw [← ei hr,← ej hr,← ek hr]
    rfl

/-- Fixed-triad time integrability of the actual quartic replacement.
This is also read off from the derivative of its AC primitive, so
no summability of the unrestricted quartic series is used. -/
theorem quartic_integrable (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (x : Pair d) {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (quarticSupply p x) volume 0 T := by
  obtain ⟨y,hy,_,hd⟩ := native_triad_primitive p hν x hT
  have hc : ContinuousOn y (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hy.continuousOn
  have hD := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1
    hy.intervalIntegrable_deriv
  have hY := hc.integrableOn_Icc.const_mul (triadRate d ν x)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2
  apply (hD.add hY).congr
  filter_upwards [hd.filter_mono (ae_mono (Measure.restrict_le_self (s:=Icc 0 T))),
    ae_restrict_mem (show MeasurableSet (Icc (0:ℝ) T) from measurableSet_Icc)]
    with r hdr hr
  change deriv y r+triadRate d ν x*y r=quarticSupply p x r
  rw [(hdr hr).deriv]
  ring

/-- Native signed triad variation of constants in integrating-factor
form. It includes all three projected replacement terms. -/
theorem native_triad_factor (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (x : Pair d) {T : ℝ} (hT : 0 < T) :
    (∫ r in 0..T,Real.exp (triadRate d ν x*r)*quarticSupply p x r) =
      Real.exp (triadRate d ν x*T)*transfer d (p.1 T) x-
        transfer d (p.1 0) x := by
  obtain ⟨y,hy,he,hd⟩ := native_triad_primitive p hν x hT
  have hd' : ∀ᵐ r, r ∈ Icc 0 T →
      HasDerivAt y (quarticSupply p x r-triadRate d ν x • y r) r := by
    simpa only [smul_eq_mul] using hd
  have H := damped_factor y (quarticSupply p x) (triadRate d ν x) T hT.le
    hy (quartic_integrable p hν x hT) hd'
  rw [← he (show T ∈ Icc 0 T from ⟨hT.le,le_rfl⟩),
    ← he (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)] at H
  simpa only [smul_eq_mul] using H

#check @damped_cubic_derivative
#check @native_triad_primitive
#check @quartic_integrable
#check @native_triad_factor

end
end AttackOnStokes.Bridges.O2PeriodicTriadEvolution
