import Spine.Bridges.O6PeriodicSpatialWitness
import Spine.Bridges.O4PeriodicWeakLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# O6: modal weak momentum of the reconstructed periodic graph

Use O4's literal signed-convection readout in the reverse direction.
The reached native graph supplies a continuous modal primitive on
each slab, with the original physical initial trace. This is obtained
from the actual Stokes time primitive and projected nonlinear equation,
not from a previously assumed physical weak momentum equation.

The O2 scalar spatial pairing proof is generalized to a single
physical slice and its representatives (no LHPath input). Combining
the two gives the full physical momentum integral for each separated
transverse Fourier test. The final extension from these tests to
arbitrary smooth compact spacetime solenoidal tests is still needed.

Source candidate only. No fixed-law nonlinear tightness, compiler pass
or unconditional O6 closure is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6PeriodicMomentumModes

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology ContDiff InnerProductSpace BigOperators ComplexConjugate
open D3_QFB.EnergyPath WeakQFDimensional
open O2PeriodicSignedWork O2PeriodicKineticCalibration O2PeriodicGradientReadout
open O2PeriodicModalTests O2PeriodicModalIntegrability O2PeriodicScalarMomentum
open O2PeriodicVectorMomentum

noncomputable section

/-- The spatial calculation of O2PeriodicScalarMomentum.momentumSlice_read
uses only a physical L² slice, its raw representative, and its actual
weak gradient. Remove the unnecessary LHPath argument to avoid a
circular use of the momentum equation during O6 witness construction. -/
theorem momentumSlice_read_of_spatial {d : ℕ} {ν : ℝ}
    (v : D3_QFB.EnergyPath.Field (D3_QFB.EnergyPath.periodic d))
    (raw : ℝ → UnitAddTorus (Fin d) → Vec d)
    (grad : ℝ → Fin d → UnitAddTorus (Fin d) → Vec d) (k : Lattice d) (b : Vec d) (real : Bool)
    (η : ℝ → ℝ) (hs : ContDiff ℝ ∞ η) {t : ℝ}
    (rep : (fun y => v y) =ᵐ[(D3_QFB.EnergyPath.periodic d).μ] raw t)
    (hg : (∀ i, MemLp (grad t i) 2 (periodic d).μ) ∧
      weakGradient (periodic d) (raw t) (grad t)) :
    momentumSlice ν raw grad (separatedTest d k b real η) t =
      deriv η t * read d b real (torusFourier d (v) k) +
      η t * (read d b real (convForce d (v) k) -
        ν*waveRadius d k^2*read d b real (torusFourier d (v) k)) := by
  classical
  let P (x : UnitAddTorus (Fin d)) := pairDensity d k b real x (raw t x)
  let C (x : UnitAddTorus (Fin d)) := convDensity d k b real x (raw t x)
  let G (i : Fin d) (x : UnitAddTorus (Fin d)) := quad d k real x * ⟪grad t i x,b⟫_ℝ
  let Z := read d b real (torusFourier d (v) k)
  let F := read d b real (convForce d (v) k)
  have hp : Integrable P (periodic d).μ := by
    apply (pairDensity_integrable d (v) k b real).congr
    filter_upwards [rep] with x hx
    dsimp [P]
    rw [hx]
  have hc : Integrable C (periodic d).μ := by
    apply (convDensity_integrable d (v) k b real).congr
    filter_upwards [rep] with x hx
    dsimp [C]
    rw [hx]
  have hg' (i : Fin d) : Integrable (G i) (periodic d).μ := by
    let g : Field (periodic d) := (hg.1 i).toLp (grad t i)
    apply (quad_integrable d g k b real).congr
    filter_upwards [(hg.1 i).coeFn_toLp] with x hx
    dsimp [G,g]
    rw [hx]
  have hpRead : (∫ x, P x ∂(periodic d).μ) = Z := calc
    _ = ∫ x, pairDensity d k b real x (v x) ∂(periodic d).μ := by
      apply integral_congr_ae
      filter_upwards [rep] with x hx
      dsimp [P]
      rw [hx]
    _ = Z := pair_integral d (v) k b real
  have hcRead : (∫ x, C x ∂(periodic d).μ) = F := calc
    _ = ∫ x, convDensity d k b real x (v x) ∂(periodic d).μ := by
      apply integral_congr_ae
      filter_upwards [rep] with x hx
      dsimp [C]
      rw [hx]
    _ = F := conv_integral d (v) k b real
  have hgRead (i : Fin d) : (∫ x, G i x ∂(periodic d).μ) = angular d k i*Z := by
    change (∫ x, quad d k real x * ⟪grad t i x,b⟫_ℝ ∂(periodic d).μ) = _
    rw [weak_gradient_pair (raw t) (grad t) hg.2 k b real i,← hpRead]
  have hpoint (x : UnitAddTorus (Fin d)) :
      ⟪raw t x,deriv (fun s => separatedTest d k b real η s x) t⟫_ℝ +
        (∑ i, raw t x i *
          ⟪raw t x,dx (periodic d) (separatedTest d k b real η t) i x⟫_ℝ) -
        ν*(∑ i, ⟪grad t i x,dx (periodic d) (separatedTest d k b real η t) i x⟫_ℝ) =
      deriv η t * P x + η t * C x -
        ν*(∑ i, (η t * angular d k i)*G i x) := by
    rw [separatedTest_dt d k b real η hs]
    simp_rw [separatedTest_dx,real_inner_smul_right]
    have hC :
        (∑ i, raw t x i *
          ((η t * (angular d k i * quad d k real x))*⟪raw t x,b⟫_ℝ)) =
          η t*C x := by
      unfold C convDensity
      rw [angular_inner]
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hG :
        (∑ i, (η t * (angular d k i * quad d k real x))*⟪grad t i x,b⟫_ℝ) =
        ∑ i, (η t * angular d k i)*G i x := by
      apply Finset.sum_congr rfl
      intro i _
      unfold G
      ring
    rw [hC,hG]
    dsimp [P,pairDensity]
    ring
  have hsum : Integrable (fun x => ∑ i, (η t * angular d k i)*G i x) (periodic d).μ :=
    integrable_finsetSum Finset.univ (fun i _ => (hg' i).const_mul _)
  have hV :
      (∑ i, (η t * angular d k i)*(angular d k i*Z)) =
        η t * waveRadius d k^2 * Z := by
    rw [waveRadius_sq]
    simp only [Finset.mul_sum,Finset.sum_mul,angular]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold momentumSlice
  rw [integral_congr hpoint,integral_sub ((hp.const_mul _).add (hc.const_mul _))
      (hsum.const_mul _),integral_add (hp.const_mul _) (hc.const_mul _)]
  rw [integral_const_mul,integral_const_mul,integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => (hg' i).const_mul _)]
  simp_rw [integral_const_mul,hpRead,hcRead,hgRead,hV]
  change _ = deriv η t * Z + η t*(F-ν*waveRadius d k^2*Z)
  ring

section Graph

open FourierTrace StokesSpectrum
open O6PeriodicGraphLift O6PeriodicEnergyReadout O6PeriodicActionClosure
open O6PeriodicSpacetimeReadout O6PeriodicSpatialWitness

variable (q : ℕ)
local notation "G" => FourierTrace.periodic (q+2) true
local notation "M" => D3_QFB.EnergyPath.periodic (q+2)
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Periodic.convection q true

theorem middle_matches (U : H G) (v : E)
    (h : Matches q s (J G U) v) :
    Matches q (s+1/2) (SpectralInterpolation.middle G U) v := by
  refine ⟨h.1,?_⟩
  intro k
  rw [h.2 k,lower_read,modeRead_apply,modeRead_apply]
  exact (Measure.ae_count_iff.mp (SpectralInterpolation.read_middle G s U) k).symm

variable {ν : ℝ} (hν : 0 < ν) (x : H G)

/-- Identify the original physical coefficient derivative at almost
every time on the same solved slab. The pressure projection is exactly
the one in O2's physical modalRHS. -/
theorem slab_rate_read {T : ℝ} (hT : 0<T)
    (z : CriticalEndpoint.Slab G T) (hi : z.val.1=x)
    (sol : CriticalEndpoint.solves G false (-B) hT hν z)
    (k : FourierTrace.Lattice (q+2)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      modeRead q true (s-1) k (z.val.2.2 t) =
        modalRHS (q+2) ν (physicalTrace q hν x) k.val t := by
  filter_upwards [(CriticalEndpoint.solves_iff G false (-B) hT hν z).mp sol,
    StokesEvaluation.trace_ae (FourierTrace.scale G) hT z,
    ae_restrict_mem measurableSet_Icc] with t he ht htmem
  let U := z.val.2.1 t
  let v := physicalTrace q hν x t
  have matchHigh : Matches q s (J G U) v := by
    dsimp only [v,U]
    rw [physicalTrace_on_slab q hν x hT z hi sol htmem,ht]
    exact decodeL2_matches q s (by positivity) _
  have mid := middle_matches q U v matchHigh
  let L := modeRead q true (s-1) k
  have hvis : L (D G false U) =
      waveRadius (q+2) k.val^2 • torusFourier (q+2) v k.val := by
    change coefficients G (s-1) (D G false U) k = _
    rw [Measure.ae_count_iff.mp (CriticalPhysical.viscous_raw G false s U) k,
      ← modeRead_apply,← mid.2 k]
    rw [O6PeriodicDissipation.radius_sq q k]
    simp only [StokesSpectrum.wave,StokesSpectrum.shift,sub_zero]
  have hforce := O4PeriodicWeakLift.signed_convection_read q v
    (SpectralInterpolation.middle G U) mid k
  change z.val.2.2 t+ν • D G false U=(-B)
    (SpectralInterpolation.middle G U) (SpectralInterpolation.middle G U) at he
  have h := congrArg L he
  rw [map_add,map_smul,hvis,smul_smul] at h
  change L (z.val.2.2 t) +
    (ν*waveRadius (q+2) k.val^2) • torusFourier (q+2) v k.val =
    L ((-B) (SpectralInterpolation.middle G U) (SpectralInterpolation.middle G U)) at h
  rw [hforce] at h
  exact eq_sub_of_add_eq h

/-- Every nonzero physical coefficient satisfies the actual nonlinear
Volterra primitive on each reached slab, including the initial time.
This is the reverse direction of the earlier weak-path-to-graph lift. -/
theorem physical_modal_primitive {T : ℝ}
    (a : E) (ha : Matches q s x a)
    (reach : CriticalLifetime.Reaches G false B hν x T)
    (k : FourierTrace.Lattice (q+2)) :
    let u := physicalTrace q hν x
    let f := modalRHS (q+2) ν u k.val
    IntervalIntegrable f volume 0 T ∧
      ∀ t ∈ Icc 0 T, torusFourier (q+2) (u t) k.val =
        torusFourier (q+2) a k.val + ∫ r in 0..t,f r := by
  obtain ⟨hT,z,hi,sol⟩ := reach
  let u := physicalTrace q hν x
  let f := modalRHS (q+2) ν u k.val
  let L := modeRead q true (s-1) k
  have hrate := slab_rate_read q hν x hT z hi sol k
  have hiV : IntervalIntegrable (fun r => z.val.2.2 r) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      ((Lp.memLp z.val.2.2).integrable (by norm_num))
  have hfi : IntervalIntegrable f volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    exact (L.integrable_comp ((Lp.memLp z.val.2.2).integrable (by norm_num))).congr hrate
  refine ⟨hfi,?_⟩
  intro t ht
  have H := congrArg L (StokesEvaluation.trace_primitive (FourierTrace.scale G) hT z t ht)
  change L (J G (CriticalEndpoint.trace G hT z t)) =
    L (J G z.val.1+∫ r in 0..t,z.val.2.2 r) at H
  rw [map_add,hi,← L.intervalIntegral_comp_comm
    (hiV.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hT.le];
      exact Icc_subset_Icc_right ht.2))] at H
  change modeRead q true (s-1) k (J G (CriticalEndpoint.trace G hT z t)) =
    modeRead q true (s-1) k (J G x)+∫ r in 0..t,L (z.val.2.2 r) at H
  rw [lower_read,lower_read,show s-1+1=s by ring,← ha.2 k] at H
  have hm : Matches q s (CriticalEndpoint.trace G hT z t) (u t) := by
    dsimp only [u]
    rw [physicalTrace_on_slab q hν x hT z hi sol ht]
    exact decodeL2_matches q s (by positivity) _
  rw [← hm.2 k] at H
  refine H.trans (congrArg (fun w => torusFourier (q+2) a k.val+w) ?_)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_imp_of_ae_restrict hrate] with r hr hmem
  rw [uIoc_of_le ht.1] at hmem
  exact hr ⟨hmem.1.le,hmem.2.trans ht.2⟩

/-- The zero mode is identically zero, and its physical modal force
vanishes because its angular vector vanishes. -/
theorem zero_mode_primitive (a : E) (ha : Matches q s x a) {T : ℝ}
    (hT : 0≤T) :
    let u := physicalTrace q hν x
    let f := modalRHS (q+2) ν u 0
    IntervalIntegrable f volume 0 T ∧
      ∀ t ∈ Icc 0 T, torusFourier (q+2) (u t) 0 =
        torusFourier (q+2) a 0+∫ r in 0..t,f r := by
  let u := physicalTrace q hν x
  have hz : latticeVector (q+2) (0 : ModifiedNSE.Mode (q+2))=0 := by
    ext i
    simp [latticeVector]
  have hf : modalRHS (q+2) ν u 0 = 0 := by
    funext t
    simp [modalRHS,convForce,waveRadius,hz]
  refine ⟨?_,?_⟩
  · rw [hf]
    exact intervalIntegrable_zero
  · intro t ht
    rw [hf,ha.1]
    have h := (decodeL2_matches q s (by positivity)
      (CriticalLifetime.velocity G false B hν x t)).1
    change torusFourier (q+2) (u t) 0=0 at h
    simpa only [integral_zero,add_zero] using h

/-- The full family of physical modes is covered, including the
excluded lattice origin. -/
theorem all_modes_primitive (a : E) (ha : Matches q s x a)
    {T : ℝ} (reach : CriticalLifetime.Reaches G false B hν x T)
    (k : ModifiedNSE.Mode (q+2)) :
    let u := physicalTrace q hν x
    let f := modalRHS (q+2) ν u k
    IntervalIntegrable f volume 0 T ∧
      ∀ t ∈ Icc 0 T, torusFourier (q+2) (u t) k =
        torusFourier (q+2) a k+∫ r in 0..t,f r := by
  by_cases hk : k=0
  · subst k
    obtain ⟨hT,_,_,_⟩ := reach
    exact zero_mode_primitive q hν x a ha hT.le
  · exact physical_modal_primitive q hν x a ha reach ⟨k,hk⟩

end Graph

section Integration

/-- Time integration by parts for an actual scalar modal primitive.
The final endpoint of the test is zero but its initial value is
retained. In particular this is stronger than an interior-only
distributional equation. -/
theorem scalar_primitive_test {T : ℝ} (hT : 0<T)
    (Z F η : ℝ → ℝ) (Z0 : ℝ)
    (hF : IntervalIntegrable F volume 0 T)
    (primitive : ∀ t ∈ Icc 0 T, Z t=Z0+∫ r in 0..t,F r)
    (smooth : ContDiff ℝ ∞ η) (endZero : η T=0) :
    (∫ t in Icc 0 T, deriv η t*Z t+η t*F t)+η 0*Z0=0 := by
  let Y (t : ℝ) := Z0+∫ r in 0..t,F r
  have hY : AbsolutelyContinuousOnInterval Y 0 T :=
    ((contDiffOn_const (n:=1) (c:=Z0)).absolutelyContinuousOnInterval).add
      (StokesBand.ac_integral hF)
  have heta : AbsolutelyContinuousOnInterval η 0 T :=
    (smooth.of_le (by simp : (1:WithTop ℕ∞)≤∞)).contDiffOn.absolutelyContinuousOnInterval
  have hYder : ∀ᵐ t, t∈Icc 0 T → HasDerivAt Y (F t) t := by
    filter_upwards [hF.ae_hasDerivAt_integral] with t ht htI
    exact (ht ((uIcc_of_le hT.le).symm ▸ htI) 0 left_mem_uIcc).const_add Z0
  have H := heta.integral_deriv_mul_eq_sub hY
  have eq :
      (∫ t in 0..T, deriv η t*Z t+η t*F t) =
        ∫ t in 0..T, deriv η t*Y t+η t*deriv Y t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hYder] with t hd ht
    rw [uIoc_of_le hT.le] at ht
    have hmem : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
    rw [primitive t hmem,(hd hmem).deriv]
  rw [intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc] at eq
  rw [eq,H,endZero,zero_mul]
  simp [Y]

open FourierTrace StokesSpectrum
open O6PeriodicGraphLift O6PeriodicEnergyReadout O6PeriodicSpatialWitness

variable (q : ℕ)
local notation "G" => FourierTrace.periodic (q+2) true
local notation "M" => D3_QFB.EnergyPath.periodic (q+2)
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Periodic.convection q true

/-- On the canonical physical path the genuine weak momentum integral
vanishes for each separated transverse Fourier test. This uses the
constructed raw and gradient representatives, not an LHPath premise. -/
theorem separated_momentum_of_globalReach {ν : ℝ} (hν : 0<ν)
    (x : H G) (a : E) (ha : Matches q s x a)
    (reach : GlobalReach q hν x)
    (R : SpatialReadout q hν x a)
    (k : ModifiedNSE.Mode (q+2)) (b : Vec (q+2))
    (hb : ∑ i : Fin (q+2), angular (q+2) k i*b i=0)
    (real : Bool) (η : ℝ → ℝ) (smooth : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) :
    (∫ t in Ici 0, momentumSlice ν R.raw R.grad
      (separatedTest (q+2) k b real η) t) +
      (∫ y, ⟪a y,separatedTest (q+2) k b real η 0 y⟫_ℝ ∂M.μ)=0 := by
  let u := physicalTrace q hν x
  let L := read (q+2) b real
  let Z (t : ℝ) := L (torusFourier (q+2) (u t) k)
  let F (t : ℝ) := L (modalRHS (q+2) ν u k t)
  let Z0 := L (torusFourier (q+2) a k)
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport η) from hc).bddAbove
  let T : ℝ := max 1 (C+1)
  have hT : 0<T := zero_lt_one.trans_le (le_max_left _ _)
  have support_lt (t : ℝ) (ht : t∈tsupport η) : t<T := by
    have htC : t≤C := hC ht
    exact (lt_of_le_of_lt htC (lt_add_one C)).trans_le (le_max_right _ _)
  have endZero : η T=0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl T) (support_lt T h))
  obtain ⟨hfi,prim⟩ := all_modes_primitive q hν x a ha (reach T hT) k
  have hF : IntervalIntegrable F volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    exact L.integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hfi)
  have hp (t : ℝ) (ht : t∈Icc 0 T) : Z t=Z0+∫ r in 0..t,F r := by
    have h := congrArg L (prim t ht)
    rw [map_add,← L.intervalIntegral_comp_comm
      (hfi.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hT.le];
        exact Icc_subset_Icc_right ht.2))] at h
    exact h
  have htime := scalar_primitive_test hT Z F η Z0 hF hp smooth endZero
  have read_eq : momentumSlice ν R.raw R.grad
      (separatedTest (q+2) k b real η) =ᵐ[volume.restrict (Ici 0)]
      fun t => deriv η t*Z t+η t*F t := by
    filter_upwards [R.gradient] with t ht
    rw [momentumSlice_read_of_spatial (u t) R.raw R.grad k b real η smooth
      (R.rawRep t) ht]
    change _ = deriv η t*L (torusFourier (q+2) (u t) k)+
      η t*L (modalRHS (q+2) ν u k t)
    rw [modalRHS_read (q+2) ν u k b hb real t]
  have init : (∫ y, ⟪a y,separatedTest (q+2) k b real η 0 y⟫_ℝ ∂M.μ) =
      η 0*Z0 := by
    rw [← pair_integral (q+2) a k b real,← integral_const_mul]
    apply integral_congr
    intro y
    simp [separatedTest,pairDensity,real_inner_smul_right,mul_assoc]
  have cut : (∫ t in Ici 0, deriv η t*Z t+η t*F t) =
      ∫ t in Icc 0 T,deriv η t*Z t+η t*F t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
    intro t ht
    have hn : t∉tsupport η := fun h =>
      ht.2 ⟨ht.1,(support_lt t h).le⟩
    have h0 := image_eq_zero_of_notMem_tsupport hn
    have hd : deriv η t=0 := notMem_support.mp
      (fun h => hn (support_deriv_subset h))
    rw [h0,hd,zero_mul,zero_mul,add_zero]
  rw [integral_congr_ae read_eq,init,cut]
  exact htime

end Integration

#check @momentumSlice_read_of_spatial
#check @all_modes_primitive
#check @scalar_primitive_test
#check @separated_momentum_of_globalReach

end
end AttackOnStokes.Bridges.O6PeriodicMomentumModes
