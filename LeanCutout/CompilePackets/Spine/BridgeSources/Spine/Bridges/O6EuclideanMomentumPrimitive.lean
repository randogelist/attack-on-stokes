import Spine.Bridges.O6EuclideanMomentumPairing
import Spine.Bridges.O6PeriodicMomentumModes

/-!
# O6: Euclidean viscous readout and physical time primitive

Transfer the viscous graph multiplier to the negative Laplacian of
a real Schwartz test. The actual reconstructed weak gradients then
identify the physical viscous pairing. No spectral gap, annulus
restriction or regularity of the physical time derivative is used.

On each reached slab the bounded Schwartz dual reads the native
Stokes primitive. Both signed work terms are the literal physical
ones for the same spatial witness. This supplies every fixed
solenoidal Schwartz test, and time integration by parts supplies
its smooth compactly supported scalar time multiples.

The final extension to arbitrary moving compact tests remains
separate. No fixed-law tightness or compiler evidence is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6EuclideanMomentumPrimitive

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology Interval InnerProductSpace BigOperators
  ComplexConjugate FourierTransform SchwartzMap LineDeriv ContDiff
open D3_QFB.EnergyPath WeakQFDimensional
open O6EuclideanEnergyReadout O6EuclideanDissipation
open O6EuclideanSpatialWitness O6EuclideanMomentumPairing
open QFAAdmissionPlanarWork (dTest dx_dTest weakGradient_schwartz)
noncomputable section

variable (q : ℕ)
local notation "d" => (q+2)
local notation "X" => Vec d
local notation "G" => FourierTrace.euclidean d
local notation "M" => D3_QFB.EnergyPath.euclidean d
local notation "E" => Field M
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Euclidean.convection q

def lap (φ : Test q) : Test q := ∑ i : Fin d,dTest i (dTest i φ)

theorem spectrum_dTest (φ : Test q) (i : Fin d) (ξ : X) :
    spectrum q (dTest i φ) ξ =
      ((2*Real.pi*Complex.I)*(ξ i:ℂ)) • spectrum q φ ξ := by
  let e : X := EuclideanSpace.single i 1
  have hc : (dTest i φ).postcompCLM (complexify d) =
      dTest i (φ.postcompCLM (complexify d)) := by
    apply SchwartzMap.ext
    intro y
    change complexify d (fderiv ℝ φ y e)=
      fderiv ℝ (fun z => complexify d (φ z)) y e
    have H := ((complexify d).hasFDerivAt.comp y (φ.hasFDerivAt y)).fderiv
    exact (congrArg (fun L : X →L[ℝ] QFAAdmissionGradient.CVec d => L e) H).symm
  unfold spectrum
  rw [hc]
  change (𝓕 (∂_{e} (φ.postcompCLM (complexify d))) :
    Spectrum q) ξ=_
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (fun z : X => inner ℝ z e).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.smul_apply,SchwartzMap.smulLeftCLM_apply_apply hg,
    show inner ℝ ξ e=ξ i by simp [e,EuclideanSpace.inner_single_right],
    ← Complex.coe_smul,smul_smul]

theorem spectrum_dTest_sq (φ : Test q) (i : Fin d) (ξ : X) :
    spectrum q (dTest i (dTest i φ)) ξ =
      (-(angular q i ξ)^2:ℝ) • spectrum q φ ξ := by
  rw [spectrum_dTest,spectrum_dTest,smul_smul,← Complex.coe_smul]
  congr 1
  unfold angular
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- The native wave multiplier is exactly minus the physical test
Laplacian, with the original 2π convention. -/
theorem spectrum_lap (φ : Test q) (ξ : X) :
    spectrum q (lap q φ) ξ= (-StokesSpectrum.wave G true ξ) • spectrum q φ ξ := by
  have hs : spectrum q (lap q φ)=
      ∑ i : Fin d,spectrum q (dTest i (dTest i φ)) := by
    unfold spectrum lap
    change (fourierCLM ℂ (Spectrum q))
      ((SchwartzMap.postcompCLM (complexify d))
        (∑ i : Fin d,dTest i (dTest i φ)))=_
    rw [map_sum,map_sum] <;> rfl
  rw [hs,SchwartzMap.sum_apply]
  simp_rw [spectrum_dTest_sq]
  rw [← Finset.sum_smul,Finset.sum_neg_distrib,angular_sum_sq q]

theorem middle_matches (U : H G) (v : E) (hv : Matches q s (J G U) v) :
    Matches q (s+1/2) (SpectralInterpolation.middle G U) v :=
  hv.trans ((adjacent_coefficients G s U).trans
    (SpectralInterpolation.read_middle G s U).symm)

/-- Read the native viscous term by transferring its multiplier to
the literal Schwartz test. The lower coordinate may have negative order. -/
theorem viscous_pair_lap (U : H G) (φ : Test q) :
    pair q (s-1) (spectrum q φ) (D G true U)=
      -pair q s (spectrum q (lap q φ)) (J G U) := by
  rw [pair_integral,pair_integral]
  have h :
      (∫ ξ : X,⟪spectrum q φ ξ,coefficients G (s-1) (D G true U) ξ⟫_ℂ)=
      -(∫ ξ : X,⟪spectrum q (lap q φ) ξ,coefficients G s (J G U) ξ⟫_ℂ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [CriticalPhysical.viscous_raw G true s U,
      adjacent_coefficients G s U,SpectralInterpolation.read_middle G s U] with ξ hd hj hm
    rw [hd,hm,hj,spectrum_lap q φ,inner_smul_ofReal_left,inner_smul_ofReal_right]
    simp
  rw [h,Complex.neg_re]

/-- Both sides of the physical diffusion identity are integrable
on the whole Euclidean space by L²-Schwartz pairing. -/
theorem gradient_lap_pair (U : H G) (v : E)
    (hv : Matches q s (J G U) v) (φ : Test q) :
    (∫ y : X,∑ i : Fin d,⟪derivativeRead q i U y,dx M φ i y⟫_ℝ)=
      -(∫ y : X,⟪v y,lap q φ y⟫_ℝ) := by
  let w (i : Fin d) := derivativeRead q i U
  have hw := O6EuclideanWeakSpatial.matched_weakGradient q U v hv
  have hi (i : Fin d) : Integrable (fun y : X => ⟪w i y,dTest i φ y⟫_ℝ) volume :=
    (O3WindowWorkConvergence.inner_pair volume (fun y => w i y)
      (fun y => dTest i φ y) (Lp.memLp (w i)) ((dTest i φ).memLp 2 volume)).1
  have hj (i : Fin d) : Integrable
      (fun y : X => ⟪v y,dTest i (dTest i φ) y⟫_ℝ) volume :=
    (O3WindowWorkConvergence.inner_pair volume (fun y => v y)
      (fun y => dTest i (dTest i φ) y) (Lp.memLp v)
        ((dTest i (dTest i φ)).memLp 2 volume)).1
  simp_rw [dx_dTest]
  change (∫ y : X,∑ i : Fin d,⟪w i y,dTest i φ y⟫_ℝ)=_
  unfold lap
  simp only [SchwartzMap.sum_apply,inner_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i),
    integral_finsetSum Finset.univ (fun i _ => hj i),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact weakGradient_schwartz v (fun y => v y) (fun j y => w j y) w
    EventuallyEq.rfl (fun _ => EventuallyEq.rfl) hw i (dTest i φ)

theorem viscous_pair_physical (U : H G) (v : E)
    (hv : Matches q s (J G U) v) (φ : Test q) :
    pair q (s-1) (spectrum q φ) (D G true U)=
      ∫ y : X,∑ i : Fin d,⟪derivativeRead q i U y,dx M φ i y⟫_ℝ := by
  rw [viscous_pair_lap q U φ,pair_physical q s (J G U) v hv,
    gradient_lap_pair q U v hv φ]

section Time

variable {ν : ℝ} (hν : 0<ν) (x : H G) (a : E)
variable (R : SpatialReadout q hν x a)

def pairing (φ : Test q) (t : ℝ) : ℝ :=
  ∫ y : X,⟪R.raw t y,φ y⟫_ℝ

def work (φ : Test q) (t : ℝ) : ℝ :=
  ∫ y : X,(∑ i : Fin d,R.raw t y i*⟪R.raw t y,dx M φ i y⟫_ℝ) -
    ν*(∑ i : Fin d,⟪R.grad t i y,dx M φ i y⟫_ℝ)

def initialPair (φ : Test q) : ℝ := ∫ y : X,⟪a y,φ y⟫_ℝ

theorem pairing_on_slab {T : ℝ} (hT : 0<T)
    (z : CriticalEndpoint.Slab G T) (hi : z.val.1=x)
    (sol : CriticalEndpoint.solves G true (-B) hT hν z)
    (φ : Test q) (t : ℝ) (ht : t∈Icc 0 T) :
    pairing q hν x a R φ t=
      pair q s (spectrum q φ) (CriticalEndpoint.trace G hT z t) := by
  have hm : Matches q s (CriticalEndpoint.trace G hT z t)
      (physicalTrace q hν x t) := by
    rw [trace_on_slab q hν x hT z hi sol ht]
    exact decode_matches q s (by positivity) _
  rw [pair_physical q _ _ _ hm]
  unfold pairing
  apply integral_congr_ae
  filter_upwards [R.rawRep t] with y hy
  rw [← hy]

/-- The lower-coordinate rate is the complete physical work, not an
independent forcing functional. All representative changes are on
the actual original spatial L² classes. -/
theorem work_on_slab {T : ℝ} (hT : 0<T)
    (z : CriticalEndpoint.Slab G T) (hi : z.val.1=x)
    (sol : CriticalEndpoint.solves G true (-B) hT hν z)
    (φ : Test q) (div : ∀ y : X,∑ i : Fin d,dx M φ i y i=0) :
    (fun t => pair q (s-1) (spectrum q φ) (z.val.2.2 t))=ᵐ[volume.restrict (Icc 0 T)]
      work q hν x a R φ := by
  filter_upwards [(CriticalEndpoint.solves_iff G true (-B) hT hν z).mp sol,
    StokesEvaluation.trace_ae (scale G) hT z,
    highField_on_slab q hν x hT z hi sol,ae_restrict_mem measurableSet_Icc]
    with t hsol htrace hhigh ht
  let U := z.val.2.1 t
  let v := physicalTrace q hν x t
  let L := pair q (s-1) (spectrum q φ)
  have hm : Matches q s (J G U) v := by
    dsimp only [U,v]
    rw [trace_on_slab q hν x hT z hi sol ht,htrace]
    exact decode_matches q s (by positivity) _
  have hn := nonlinear_pair_physical q (SpectralInterpolation.middle G U) v
    (middle_matches q U v hm) φ div
  have hd := viscous_pair_physical q U v hm φ
  change z.val.2.2 t+ν • D G true U=(-B)
    (SpectralInterpolation.middle G U) (SpectralInterpolation.middle G U) at hsol
  have H := congrArg L hsol
  rw [map_add,map_smul] at H
  change L (z.val.2.2 t)+ν*L (D G true U)=
    L ((-B) (SpectralInterpolation.middle G U) (SpectralInterpolation.middle G U)) at H
  change L (z.val.2.2 t)=work q hν x a R φ t
  have he : work q hν x a R φ t =
      (∫ y : X,∑ i : Fin d,v y i*⟪v y,dx M φ i y⟫_ℝ) -
        ν*(∫ y : X,∑ i : Fin d,⟪derivativeRead q i U y,dx M φ i y⟫_ℝ) := by
    have gRep (i : Fin d) : (fun y => derivativeRead q i U y)=ᵐ[volume] R.grad t i := by
      have hh := R.gradRep i t
      unfold gradPath at hh
      rw [hhigh] at hh
      exact hh
    have eq : work q hν x a R φ t=
        ∫ y : X,(∑ i : Fin d,v y i*⟪v y,dx M φ i y⟫_ℝ) -
          ν*(∑ i : Fin d,⟪derivativeRead q i U y,dx M φ i y⟫_ℝ) := by
      unfold work
      apply integral_congr_ae
      filter_upwards [R.rawRep t,ae_all_iff.mpr gRep] with y hy hg
      rw [← hy]
      simp_rw [← hg]
    rw [eq,integral_sub]
    · rw [integral_const_mul]
    · apply integrable_finsetSum Finset.univ
      intro i _
      have h := integrable_finsetSum Finset.univ (fun j _ =>
        QFAAdmissionVectorMomentum.physical_tensor_pair_integrable v φ i j)
      apply h.congr
      exact .of_forall fun y => by
        rw [PiLp.inner_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Real.inner_apply]
        ring
    · apply Integrable.const_mul
      apply integrable_finsetSum Finset.univ
      intro i _
      simp_rw [dx_dTest]
      exact (O3WindowWorkConvergence.inner_pair volume
        (fun y => derivativeRead q i U y) (fun y => dTest i φ y)
        (Lp.memLp (derivativeRead q i U)) ((dTest i φ).memLp 2 volume)).1
  rw [he,← hn,← hd]
  exact eq_sub_of_add_eq H

/-- Literal physical primitive for every fixed solenoidal Schwartz
test, on the full closed reached interval, including time zero. -/
theorem physical_primitive {T : ℝ} (ha : Matches q s x a)
    (reach : CriticalLifetime.Reaches G true B hν x T)
    (φ : Test q) (div : ∀ y : X,∑ i : Fin d,dx M φ i y i=0) :
    IntervalIntegrable (work q hν x a R φ) volume 0 T ∧
      ∀ t∈Icc 0 T,pairing q hν x a R φ t=
        initialPair q a φ+∫ r in 0..t,work q hν x a R φ r := by
  obtain ⟨hT,z,hi,sol⟩ := reach
  let L := pair q (s-1) (spectrum q φ)
  have hV : IntervalIntegrable (fun t => z.val.2.2 t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      ((Lp.memLp z.val.2.2).integrable (by norm_num))
  have hr := work_on_slab q hν x a R hT z hi sol φ div
  have hI : IntervalIntegrable (work q hν x a R φ) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    exact (L.integrable_comp ((Lp.memLp z.val.2.2).integrable (by norm_num))).congr hr
  refine ⟨hI,?_⟩
  intro t ht
  have H := congrArg L (StokesEvaluation.trace_primitive (scale G) hT z t ht)
  change L (J G (CriticalEndpoint.trace G hT z t))=
    L (J G z.val.1+∫ r in 0..t,z.val.2.2 r) at H
  rw [map_add,hi,← L.intervalIntegral_comp_comm
    (hV.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hT.le];
      exact Icc_subset_Icc_right ht.2))] at H
  change pair q (s-1) (spectrum q φ) (J G (CriticalEndpoint.trace G hT z t))=
    pair q (s-1) (spectrum q φ) (J G x)+∫ r in 0..t,L (z.val.2.2 r) at H
  rw [pair_adjacent,pair_adjacent,show s-1+1=s by ring,
    ← pairing_on_slab q hν x a R hT z hi sol φ t ht,
    pair_physical q s x a ha φ] at H
  change pairing q hν x a R φ t=initialPair q a φ+∫ r in 0..t,L (z.val.2.2 r) at H
  refine H.trans (congrArg (fun c : ℝ => initialPair q a φ+c) ?_)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_imp_of_ae_restrict hr] with r hmem htR
  rw [uIoc_of_le ht.1] at htR
  exact hmem ⟨htR.1.le,htR.2.trans ht.2⟩

/-- Time integration by parts for the actual physical fixed-test
primitive. The original boundary at zero is retained exactly. -/
theorem separated_momentum {T : ℝ} (ha : Matches q s x a)
    (reach : CriticalLifetime.Reaches G true B hν x T)
    (φ : Test q) (div : ∀ y : X,∑ i : Fin d,dx M φ i y i=0)
    (η : ℝ → ℝ) (smooth : ContDiff ℝ ∞ η) (endZero : η T=0) :
    (∫ t in Icc 0 T,deriv η t*pairing q hν x a R φ t+
      η t*work q hν x a R φ t)+η 0*initialPair q a φ=0 := by
  have hT : 0<T := by obtain ⟨hT,_,_,_⟩ := reach; exact hT
  obtain ⟨hI,hp⟩ := physical_primitive q hν x a R ha reach φ div
  exact O6PeriodicMomentumModes.scalar_primitive_test hT
    (pairing q hν x a R φ) (work q hν x a R φ) η (initialPair q a φ)
    hI hp smooth endZero

end Time

#check @spectrum_lap
#check @viscous_pair_physical
#check @work_on_slab
#check @physical_primitive
#check @separated_momentum

end
end AttackOnStokes.Bridges.O6EuclideanMomentumPrimitive
