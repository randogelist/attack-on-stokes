import Spine.Bridges.O4PeriodicPhysicalReference
import Spine.Bridges.O6PeriodicEnergyReadout
import Spine.Bridges.O2PeriodicVectorMomentum
import Spine.Bridges.O2PeriodicConvectionReadout

/-! # O4: original weak-path lift into the periodic half-line graph

The O2 weak modal primitive and O6 physical L² readout are reused on
the actual original energy path. Construct the normalized half-line
force from its physical midpoint in L⁴(time; H). The modal
convolution identity identifies this force with the signed projected
physical weak momentum force. Linear Volterra uniqueness then gives
the same physical path at every nonnegative time.

The remaining midpoint input is a precise Fourier representation
in L⁴, to be constructed from the finite extended-valued physical
action. No independent strong solution, equality of paths, nonlinear
graph hit or global regularity is included in that input.

Source candidate; no native compilation receipt.
-/
namespace AttackOnStokes.Bridges.O4PeriodicWeakLift

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine O6PeriodicGraphLift O6PeriodicEnergyReadout
open WeakQFDimensional O2PeriodicSignedWork O2PeriodicModalTests
open O2PeriodicModalIntegrability O2PeriodicConvectionReadout
open scoped ENNReal Interval Topology InnerProductSpace BigOperators

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

section Volterra

/-- Scalar linear uniqueness from the continuous primitive itself.
The integrating factor is absolutely continuous, not assumed smooth. -/
private theorem scalar_zero {T : ℝ} (hT : 0 < T) (c : ℝ)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 T))
    (eq : ∀ t ∈ Icc 0 T, w t = ∫ r in 0..t, -c*w r) :
    ∀ t ∈ Icc 0 T, w t = 0 := by
  let g (t : ℝ) := ∫ r in 0..t, -c*w r
  let h (t : ℝ) := Real.exp (c*t)*g t
  have hi : IntervalIntegrable (fun r => -c*w r) volume 0 T :=
    (continuousOn_const.mul hw).intervalIntegrable_of_Icc hT.le
  have hg := hi.absolutelyContinuousOnInterval_intervalIntegral
    (c:=0) left_mem_uIcc
  have he : ContDiff ℝ 1 (fun t : ℝ => Real.exp (c*t)) := by fun_prop
  have hh : AbsolutelyContinuousOnInterval h 0 T :=
    he.contDiffOn.absolutelyContinuousOnInterval.fun_mul hg
  have hz : ∀ᵐ r, r ∈ uIcc (0:ℝ) T → HasDerivAt h 0 r := by
    filter_upwards [hi.ae_hasDerivAt_integral] with r hr hmem
    have hm : r ∈ Icc (0:ℝ) T := by rwa [uIcc_of_le hT.le] at hmem
    have hd := (((hasDerivAt_id r).const_mul c).exp).mul
      (hr hmem 0 left_mem_uIcc)
    apply hd.congr_deriv
    change c*Real.exp (c*r)*g r+Real.exp (c*r)*(-c*w r) = 0
    rw [eq r hm]
    change c*Real.exp (c*r)*g r+Real.exp (c*r)*(-c*g r) = 0
    ring
  obtain ⟨C,hC⟩ := hh.const_of_ae_hasDerivAt_zero hz
  have h0 := hC 0 left_mem_uIcc
  have hC0 : C=0 := by simpa [h,g] using h0.symm
  intro t ht
  have e := hC t (by rwa [uIcc_of_le hT.le])
  rw [hC0] at e
  have hg0 : g t=0 :=
    (mul_eq_zero.mp e).resolve_left (Real.exp_pos _).ne'
  exact (eq t ht).trans hg0

/-- Hilbert-valued homogeneous Volterra uniqueness, proved by applying
the scalar result to the original continuous linear pairings. -/
theorem volterra_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) (c : ℝ) (w : ℝ → E)
    (hw : ContinuousOn w (Icc 0 T))
    (eq : ∀ t ∈ Icc 0 T, w t = ∫ r in 0..t, (-c) • w r) :
    ∀ t ∈ Icc 0 T, w t=0 := by
  intro t ht
  let L : E →L[ℝ] ℝ := innerSL ℝ (w t)
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) :
      L (w r) = ∫ z in 0..r, -c*L (w z) := by
    have hi : IntervalIntegrable (fun z => (-c) • w z) volume 0 r :=
      ((hw.const_smul (-c)).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    calc
      _ = L (∫ z in 0..r, (-c) • w z) := congrArg L (eq r hr)
      _ = _ := by
        rw [← L.intervalIntegral_comp_comm hi]
        apply intervalIntegral.integral_congr
        intro z _
        rw [map_smul]
        rfl
  have hz := scalar_zero hT c (fun r => L (w r))
    (L.continuous.comp_continuousOn hw) he t ht
  change ⟪w t,w t⟫_ℝ=0 at hz
  rw [real_inner_self_eq_norm_sq] at hz
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (w t)])

end Volterra

variable (q : ℕ)
local notation "G" => model q
local notation "M" => D3_QFB.EnergyPath.periodic (q+2)
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Periodic.convection q true
private abbrev halfMeasure : Measure ℝ := volume.restrict (Ici (0:ℝ))
abbrev Mid := Lp (V q) 4 halfMeasure
abbrev Force := StrongMeasureman.GlobalForcing.HalfLine (V q)

local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num⟩

/-- The actual weighted midpoint input, with every nonzero physical
Fourier coefficient and the zero mode calibrated. -/
def MidpointMatches (b : Mid q) (u : ℝ → E) : Prop :=
  ∀ᵐ t ∂halfMeasure, Matches q (s+1/2) (b t) (u t)

/-- Normalized signed projected forcing, globally in L². -/
def normalizedForce (ν : ℝ) (b : Mid q) : Force q :=
  (-NormalizedResponse.scale ν) • B.holder 2 b b

theorem normalizedForce_ae (ν : ℝ) (b : Mid q) :
    ⇑(normalizedForce q ν b) =ᵐ[halfMeasure]
      fun t => (-NormalizedResponse.scale ν) • B (b t) (b t) := by
  filter_upwards [Lp.coeFn_smul (-NormalizedResponse.scale ν) (B.holder 2 b b),
    B.coeFn_holder (r:=2) b b] with t ht hb
  exact ht.trans (congrArg ((-NormalizedResponse.scale ν) • ·) hb)

theorem normalizedForce_norm (ν : ℝ) (b : Mid q) :
    ‖normalizedForce q ν b‖ ≤
      |NormalizedResponse.scale ν|*‖B‖*‖b‖^2 := by
  rw [normalizedForce,norm_smul,Real.norm_eq_abs,abs_neg]
  have h := B.norm_holder_apply_apply_le (r:=2) b b
  simpa only [pow_two,mul_assoc] using
    mul_le_mul_of_nonneg_left h (abs_nonneg (NormalizedResponse.scale ν))

/-- The registered nonlinearity has exactly the original physical
modal force, with the negative sign already fixed by the weak
momentum equation. This uses the genuine L² product HasSum. -/
theorem signed_convection_read (v : E) (b : V q)
    (hb : Matches q (s+1/2) b v) (k : FourierTrace.Lattice (q+2)) :
    modeRead q true (s-1) k (-B b b) =
      modeProject (q+2) k.val (convForce (q+2) v k.val) := by
  let raw := SpatialFlux.Periodic.raw q true b
  have hraw (j : Fin (q+2) → ℤ) :
      raw j = torusFourier (q+2) v j := by
    by_cases hj : j=0
    · subst j
      rw [show raw 0=0 from SpatialFlux.Periodic.raw_zero q true b,hb.1]
    · have h := (hb.2 ⟨j,hj⟩).symm
      rw [modeRead_apply] at h
      rw [show raw j = coefficients G (SpatialFlux.alpha q) b ⟨j,hj⟩ from
        SpatialFlux.Periodic.raw_sub q true b ⟨j,hj⟩]
      rw [show SpatialFlux.alpha q=s+1/2 by unfold SpatialFlux.alpha; ring]
      exact h
  have hw : SpatialFlux.Periodic.k q k.val = modeWave (q+2) k.val := rfl
  have hr := Measure.ae_count_iff.mp
    (SpatialFlux.Periodic.coefficients_B q true b b) k
  rw [map_neg,O6PeriodicGraphLift.convection_diagonal,modeRead_apply]
  change -coefficients G (SpatialFlux.target q) (SpatialFlux.Periodic.B q true b b) k = _
  rw [hr]
  change -(∫ j, ProjectedTensor.flux (SpatialFlux.Periodic.k q k.val)
      (raw j) (raw (k.val-j)) ∂Measure.count) = _
  have hi := ProjectedTensor.integrable_flux Measure.count
    (SpatialFlux.Periodic.input q true).mem b (SpatialFlux.Periodic.input q true).mem b
    (SpatialFlux.Periodic.k q k.val) k.val
  rw [integral_countable hi]
  simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  rw [← tsum_neg]
  have hs := (force_hasSum (q+2) v k.val).map
    (modeProject (q+2) k.val) (modeProject (q+2) k.val).continuous
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro j
  rw [hraw,hraw,hw]
  change -modeProject (q+2) k.val
      ((Complex.I*⟪modeWave (q+2) k.val,torusFourier (q+2) v j⟫_ℂ) •
        torusFourier (q+2) v (k.val-j)) =
    modeProject (q+2) k.val (forceTerm (q+2) v k.val j)
  rw [← map_neg]
  congr 1
  simp [forceTerm,neg_mul,neg_smul]

def observe {ν : ℝ} (hν : 0 < ν) (x : Coordinate q) (t : ℝ) : E :=
  decodeL2 q s (by positivity) (O4PeriodicAtlas.velocity q hν x t)

theorem observe_initial {ν : ℝ} (hν : 0 < ν) (x : Coordinate q) :
    observe q hν x 0 = decodeL2 q s (by positivity) x.fst := by
  unfold observe
  rw [O4PeriodicAtlas.velocity_initial]
  rfl

/-- A mode of the actual native finite-window Stokes trace satisfies
its forced linear primitive with the original normalized force.
This is derived from the native graph's weak time primitive. -/
theorem window_mode_primitive {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Coordinate q) (k : FourierTrace.Lattice (q+2)) :
    let y := fun t => modeRead q true s k (O4PeriodicAtlas.windowVelocity q hT hν x t)
    let g := fun t => modeRead q true (s-1) k (Real.sqrt ν • x.snd t) -
      (ν*latticeEigen k) • y t
    IntervalIntegrable g volume 0 T ∧
      ∀ t ∈ Icc 0 T, y t = modeRead q true s k x.fst + ∫ r in 0..t, g r := by
  let z := GraphData.solve G false hT hν (restriction q T x)
  let L := modeRead q true (s-1) k
  let y := fun t => modeRead q true s k (O4PeriodicAtlas.windowVelocity q hT hν x t)
  let g := fun t => L (Real.sqrt ν • x.snd t)-(ν*latticeEigen k) • y t
  let μ := volume.restrict (Icc (0:ℝ) T)
  have hm : μ ≤ halfMeasure := Measure.restrict_mono_set _ (fun _ ht => ht.1)
  have e := GraphData.data_eq G false hT hν (restriction q T x)
  have ha : z.val.1=x.fst :=
    (congrArg Prod.fst (graphEquiv_apply G false hT hν z)).symm.trans (congrArg Prod.fst e)
  have hf : (graphEquiv G false hT hν z).2 =
      Real.sqrt ν • (restriction q T x).snd := congrArg Prod.snd e
  have force : ∀ᵐ t ∂μ, (graphEquiv G false hT hν z).2 t =
      Real.sqrt ν • x.snd t := by
    rw [hf]
    filter_upwards [Lp.coeFn_smul (Real.sqrt ν) (restriction q T x).snd,
      restriction_ae q T x] with t h₁ h₂
    exact h₁.trans (congrArg (Real.sqrt ν • ·) h₂)
  have hrate : ∀ᵐ t ∂μ, L (z.val.2.2 t)=g t := by
    filter_upwards [force,StokesGraph.coordinates_force_ae (J G) (D G false) ν z,
      StokesEvaluation.trace_ae (scale G) hT z] with t hF hD hV
    have he := congrArg L (hD.symm.trans hF)
    rw [map_add,map_smul] at he
    have hvis := Measure.ae_count_iff.mp
      (CriticalPhysical.viscous_raw G false s (z.val.2.1 t)) k
    have hmid := Measure.ae_count_iff.mp
      (SpectralInterpolation.read_middle G s (z.val.2.1 t)) k
    have hh : L (D G false (z.val.2.1 t)) = latticeEigen k • y t := by
      change coefficients G (s-1) (D G false (z.val.2.1 t)) k = _
      rw [hvis,hmid]
      change _ = latticeEigen k • modeRead q true s k
        (StokesEvaluation.trace (scale G) hT z t)
      rw [hV,lower_read,modeRead_apply]
      rfl
    change L (z.val.2.2 t)=L (Real.sqrt ν • x.snd t)-(ν*latticeEigen k) • y t
    apply eq_sub_of_add_eq
    rw [hh,smul_smul] at he
    exact he
  have hi : IntervalIntegrable (fun r => z.val.2.2 r) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      ((Lp.memLp z.val.2.2).integrable (by norm_num))
  have hg : IntervalIntegrable g volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    exact (L.integrable_comp ((Lp.memLp z.val.2.2).integrable (by norm_num))).congr hrate
  refine ⟨hg,?_⟩
  intro t ht
  have hp := congrArg L (StokesEvaluation.trace_primitive (scale G) hT z t ht)
  change L (J G (StokesEvaluation.trace (scale G) hT z t)) =
    L (J G z.val.1 + ∫ r in 0..t, z.val.2.2 r) at hp
  rw [map_add,ha,← L.intervalIntegral_comp_comm
    (hi.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2))] at hp
  change modeRead q true (s-1) k (J G (StokesEvaluation.trace (scale G) hT z t)) =
    modeRead q true (s-1) k (J G x.fst)+∫ r in 0..t,L (z.val.2.2 r) at hp
  rw [lower_read,lower_read,show s-1+1=s by ring] at hp
  refine hp.trans (congrArg (fun w => modeRead q true s k x.fst+w) ?_)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_imp_of_ae_restrict hrate] with r hr hmem
  rw [uIoc_of_le ht.1] at hmem
  exact hr ⟨hmem.1.le,hmem.2.trans ht.2⟩

/-- The normalized force built from the same weighted midpoint has
the same modal projected physical forcing on every finite slab. -/
theorem normalizedForce_read {ν : ℝ} (hν : 0 < ν)
    (b : Mid q) (u : ℝ → E) (hb : MidpointMatches q b u)
    (k : FourierTrace.Lattice (q+2)) :
    ∀ᵐ t ∂halfMeasure,
      modeRead q true (s-1) k (Real.sqrt ν • normalizedForce q ν b t) =
        modeProject (q+2) k.val (convForce (q+2) (u t) k.val) := by
  filter_upwards [normalizedForce_ae q ν b,hb] with t hf hm
  rw [hf,smul_smul]
  have hc : Real.sqrt ν * (-NormalizedResponse.scale ν) = -1 := by
    unfold NormalizedResponse.scale
    rw [mul_neg,mul_inv_cancel₀ (Real.sqrt_pos.mpr hν).ne']
  rw [hc,neg_one_smul]
  exact signed_convection_read q _ _ hm k

/-- No independent strong trajectory is assumed. The actual original
weak modal primitives determine every coefficient of the constructed
half-line Stokes trace, including the initial endpoint. -/
theorem GGH_PERIODIC_SAME_PATH_OF_MIDPOINT {ν : ℝ} (hν : 0 < ν)
    (a : V q) (p : LHPath M ν (decodeL2 q s (by positivity) a))
    (b : Mid q) (hb : MidpointMatches q b p.1) :
    let x : Coordinate q := WithLp.toLp 2 (a,normalizedForce q ν b)
    ∀ t : ℝ, 0 ≤ t → observe q hν x t = p.1 t := by
  let x : Coordinate q := WithLp.toLp 2 (a,normalizedForce q ν b)
  intro t ht
  let T := t+1
  have hT : 0<T := by dsimp [T]; linarith
  have htT : t ∈ Icc 0 T := ⟨ht,by dsimp [T]; linarith⟩
  have H := decodeL2_matches q s (by positivity) (O4PeriodicAtlas.velocity q hν x t)
  apply fourier_injective q
  intro k
  by_cases hk : k=0
  · subst k
    have hz : torusFourier (q+2) (p.1 t) 0=0 := by
      apply O2PeriodicKineticDecay.zero_mode_of_mean
      calc
        _ = ∫ y, p.2.raw t y ∂M.μ := integral_congr_ae (p.2.represents t ht)
        _ = 0 := p.2.mean rfl t ht
    exact H.1.trans hz.symm
  let l : FourierTrace.Lattice (q+2) := ⟨k,hk⟩
  let y := fun r => modeRead q true s l (O4PeriodicAtlas.windowVelocity q hT hν x r)
  let v := fun r => torusFourier (q+2) (p.1 r) k
  let g := fun r => modeRead q true (s-1) l (Real.sqrt ν • x.snd r) -
    (ν*latticeEigen l) • y r
  let f := modalRHS (q+2) ν p.1 k
  obtain ⟨hgi,hy⟩ := window_mode_primitive q hT hν x l
  have hfi : IntervalIntegrable f volume 0 T := modalRHS_integrable p hν k hT.le
  have hv := (O2PeriodicVectorMomentum.native_modal_primitive p hν k hT).2.1
  have hinit := (decodeL2_matches q s (by positivity) a).2 l
  have hforce := (normalizedForce_read q hν b p.1 hb l).filter_mono
    (ae_mono (Measure.restrict_mono_set _ (fun _ hr => hr.1) :
      volume.restrict (Icc 0 T) ≤ halfMeasure))
  have hradius : waveRadius (q+2) k ^ 2 = latticeEigen l := by
    rw [O2PeriodicKineticCalibration.waveRadius_sq]
    change (∑ i : Fin (q+2), (2*Real.pi*(k i:ℝ))^2) = _
    unfold latticeEigen
    simp_rw [mul_pow (2*Real.pi),← Finset.mul_sum]
    ring
  have hgdiff : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      g r-f r = (-(ν*latticeEigen l)) • (y r-v r) := by
    filter_upwards [hforce] with r hr
    change modeRead q true (s-1) l (Real.sqrt ν • normalizedForce q ν b r) -
      (ν*latticeEigen l) • y r - (modeProject (q+2) k (convForce (q+2) (p.1 r) k) -
      (ν*waveRadius (q+2) k^2) • v r) = _
    rw [hr,hradius,neg_smul,smul_sub]
    abel
  have hzero := volterra_zero hT (ν*latticeEigen l) (fun r => y r-v r)
    (((modeRead q true s l).continuous.comp_continuousOn
      (O4PeriodicAtlas.windowVelocity_cont q hT hν x)).sub
        ((modal_continuous p k).mono Icc_subset_Ici_self)) (by
      intro r hr
      have hy' := hy r hr
      have hv' := hv hr
      change y r = modeRead q true s l a + ∫ z in 0..r,g z at hy'
      change v r = torusFourier (q+2) (decodeL2 q s (by positivity) a) k +
        ∫ z in 0..r,f z at hv'
      rw [hy',hv',hinit,add_sub_add_left_eq_sub]
      have sub : uIcc (0:ℝ) r ⊆ uIcc 0 T := by
        rw [uIcc_of_le hr.1,uIcc_of_le hT.le]
        exact Icc_subset_Icc_right hr.2
      rw [← intervalIntegral.integral_sub (hgi.mono_set sub) (hfi.mono_set sub)]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict hgdiff] with z hz hzI
      rw [uIoc_of_le hr.1] at hzI
      exact hz ⟨hzI.1.le,hzI.2.trans hr.2⟩) t htT
  have e : y t=v t := sub_eq_zero.mp hzero
  change torusFourier (q+2) (observe q hν x t) k = _
  rw [show torusFourier (q+2) (observe q hν x t) k =
      modeRead q true s l (O4PeriodicAtlas.velocity q hν x t) from H.2 l,
    O4PeriodicAtlas.velocity_on_window q hT hν x htT]
  exact e

/-- The same-path readout makes the native finite-window middle
coordinate equal to the original physical midpoint almost everywhere. -/
theorem middle_matches_on_window {ν T : ℝ} (hν : 0 < ν) (hT : 0<T)
    (a : V q) (p : LHPath M ν (decodeL2 q s (by positivity) a))
    (b : Mid q) (hb : MidpointMatches q b p.1) :
    let x : Coordinate q := WithLp.toLp 2 (a,normalizedForce q ν b)
    GraphData.mid G (b:=false) (hT:=hT) (hν:=hν) (restriction q T x)
      =ᵐ[volume.restrict (Icc 0 T)] fun t => b t := by
  let x : Coordinate q := WithLp.toLp 2 (a,normalizedForce q ν b)
  let z := GraphData.solve G false hT hν (restriction q T x)
  have hm : volume.restrict (Icc 0 T) ≤ halfMeasure :=
    Measure.restrict_mono_set _ (fun _ ht => ht.1)
  filter_upwards [hb.filter_mono (ae_mono hm),
    StokesEvaluation.trace_ae (scale G) hT z,ae_restrict_mem measurableSet_Icc]
    with t hB hV ht
  have hpath := GGH_PERIODIC_SAME_PATH_OF_MIDPOINT q hν a p b hb t ht.1
  have H := decodeL2_matches q s (by positivity) (O4PeriodicAtlas.velocity q hν x t)
  apply mode_ext q true (s+1/2)
  intro k
  change coefficients G (s+1/2) (SpectralInterpolation.middle G (z.val.2.1 t)) k =
    modeRead q true (s+1/2) k (b t)
  rw [← hB.2 k]
  have h := H.2 k
  change torusFourier (q+2) (observe q hν x t) k.val =
    modeRead q true s k (O4PeriodicAtlas.velocity q hν x t) at h
  rw [hpath,O4PeriodicAtlas.velocity_on_window q hT hν x ht] at h
  change _ = modeRead q true s k (StokesEvaluation.trace (scale G) hT z t) at h
  rw [hV,lower_read,modeRead_apply] at h
  rw [h]
  exact Measure.ae_count_iff.mp (SpectralInterpolation.read_middle G s (z.val.2.1 t)) k

/-- The global graph hit is a consequence of the same-path modal
identification. It is not a premise of the weak-path lift. -/
theorem GGH_PERIODIC_WEAK_GRAPH_LIFT_OF_MIDPOINT {ν : ℝ} (hν : 0 < ν)
    (a : V q) (p : LHPath M ν (decodeL2 q s (by positivity) a))
    (b : Mid q) (hb : MidpointMatches q b p.1) :
    ∃ x : Coordinate q,
      criticalDuhamelGraph (O4PeriodicGraph.product q hν) x = O4PeriodicGraph.heat q a ∧
      ∀ t : ℝ, 0 ≤ t → observe q hν x t = p.1 t := by
  let x : Coordinate q := WithLp.toLp 2 (a,normalizedForce q ν b)
  refine ⟨x,?_,GGH_PERIODIC_SAME_PATH_OF_MIDPOINT q hν a p b hb⟩
  have hP : O4PeriodicGraph.product q hν x x =
      WithLp.toLp 2 (0,normalizedForce q ν b) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (O4PeriodicGraph.stokesData q hν).circle_trace x x
    · apply Lp.ext
      apply StrongMeasureman.GlobalForcing.ae_of_windows
      intro n
      let T := horizon n
      let hT := horizon_pos n
      have hm : volume.restrict (Icc 0 T) ≤ halfMeasure :=
        Measure.restrict_mono_set _ (fun _ ht => ht.1)
      have hp := O4PeriodicGraph.product_restrict q hν x x n
      rw [O4PeriodicGraph.windowProduct_eq] at hp
      have h := congrArg (fun z : Window q T => z.snd) hp
      have hr := restriction_ae q T (O4PeriodicGraph.product q hν x x)
      rw [h] at hr
      filter_upwards [hr,window_force_ae q hT hν (restriction q T x) (restriction q T x),
        middle_matches_on_window q hν hT a p b hb,
        (normalizedForce_ae q ν b).filter_mono (ae_mono hm)] with t h₁ h₂ h₃ h₄
      exact (h₁.symm.trans h₂).trans (by rw [h₃]; exact h₄.symm)
  change x-O4PeriodicGraph.product q hν x x = O4PeriodicGraph.heat q a
  rw [hP]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change a-0=a
    simp
  · change normalizedForce q ν b-normalizedForce q ν b=0
    simp

theorem strict_admitted_of_midpoint {ν : ℝ} (hν : 0 < ν)
    (a : V q) (p : LHPath M ν (decodeL2 q s (by positivity) a))
    (b : Mid q) (hb : MidpointMatches q b p.1) :
    ∃ w : GGHRegularRepresentative (O4PeriodicGraph.product q hν)
      (O4PeriodicGraph.heat q) (O4PeriodicGraph.trace q)
      (O4PeriodicPhysicalData.smoothData q)
      (O4PeriodicPhysicalReference.PhysicalReference q hν), w.readout = a := by
  obtain ⟨x,hx,_⟩ := GGH_PERIODIC_WEAK_GRAPH_LIFT_OF_MIDPOINT q hν a p b hb
  apply (O4PeriodicPhysicalReference.GGH_PERIODIC_STRICT_PHYSICAL_REFERENCE_ADMISSION q hν a).mp
  exact (O4PeriodicAtlas.admitted_iff q hν a).mpr ⟨x,hx⟩

#check @normalizedForce_norm
#check @signed_convection_read
#check @volterra_zero
#check @GGH_PERIODIC_SAME_PATH_OF_MIDPOINT
#check @GGH_PERIODIC_WEAK_GRAPH_LIFT_OF_MIDPOINT
#check @strict_admitted_of_midpoint

end
end AttackOnStokes.Bridges.O4PeriodicWeakLift
