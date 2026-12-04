import Spine.Bridges.O4PeriodicWeakLift
import Spine.Bridges.O6PeriodicDissipation
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # O4: finite physical action supplies the actual L⁴ midpoint

Use the original weak path and the literal extended-valued physical
Fourier charge. The pointwise weighted coefficient representative
exists at every finite-charge nonnegative time. Finite spectral bands
are continuous on the half-line by native modal continuity and the
finite-support norm identity. Their almost-everywhere Hilbert limit
therefore supplies a strongly measurable representative.

The exact midpoint norm equality, not merely a bound on finite
partial sums, identifies the resulting L⁴ Bochner class with the
physical action. The same-path graph lift is then the receiving
theorem of O4PeriodicWeakLift.

No new path, global regularity hypothesis or midpoint representation
premise is added to the final lift. Source candidate only.
-/
namespace AttackOnStokes.Bridges.O4PeriodicActionLift

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine O4PeriodicWeakLift O6PeriodicGraphLift
open O6PeriodicEnergyReadout WeakQFDimensional DimensionalGGHMMSM
open scoped ENNReal Interval Topology InnerProductSpace BigOperators ComplexConjugate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable (q : ℕ)
local notation "G" => O4PeriodicHalfLine.model q
local notation "M" => D3_QFB.EnergyPath.periodic (q+2)
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((q:ℝ)/2)
local notation "r" => (((q+1:ℕ):ℝ)/2)
abbrev K := FourierTrace.Lattice (q+2)
private abbrev halfMeasure : Measure ℝ := volume.restrict (Ici (0:ℝ))
private abbrev radius (k : K q) := O2PeriodicSignedWork.waveRadius (q+2) k.val

private theorem radius_pos (k : K q) : 0 < radius q k := by
  have hn := O2PeriodicSignedWork.waveRadius_nonneg (q+2) k.val
  have hs := O6PeriodicDissipation.radius_sq q k
  have hm := G.one_le k
  by_contra! h
  have hz : radius q k=0 := le_antisymm h hn
  change radius q k^2=G.m k at hs
  rw [hz,zero_pow (by decide : (2:ℕ)≠0)] at hs
  linarith

private theorem radius_weight (k : K q) : G.m k = radius q k^2 :=
  (O6PeriodicDissipation.radius_sq q k).symm

/-- This identity holds for all physical fields, even when the charge
is infinite. It does not first convert an ENNReal charge to Real. -/
theorem charge_as_energy (v : E) :
    torusSq (q+2) (q+1) v =
      SobolevProduct.energy G.μ (radius q) (q+1)
        (fun k : K q => ‖torusFourier (q+2) v k.val‖ₑ) := by
  let f (k : Fin (q+2) → ℤ) := if k=0 then (0:ℝ≥0∞) else
    ENNReal.ofReal (O2PeriodicSignedWork.waveRadius (q+2) k^(q+1) *
      ‖torusFourier (q+2) v k‖^2)
  have f0 : f 0=0 := by simp [f]
  calc
    _ = ∫⁻ k, f k ∂Measure.count := by
      rw [lintegral_count] <;> rfl
    _ = ∫⁻ k : K q, f k.val ∂Measure.count :=
      SpatialFlux.Periodic.omit_zero f f0
    _ = ∫⁻ k : K q, ENNReal.ofReal (radius q k^(q+1) *
        ‖torusFourier (q+2) v k.val‖^2) ∂Measure.count := by
      apply lintegral_congr
      intro k
      simp [f,k.property,radius]
    _ = _ := by
      simpa only [ofReal_norm] using
        O6PhysicalMidpoint.moment_eq_energy G.μ (radius q)
          (fun k : K q => ‖torusFourier (q+2) v k.val‖)
          (fun k => (radius_pos q k).le) (fun _ => norm_nonneg _) (q+1)

theorem matched_midpoint_charge {v : E} {x : V q}
    (h : Matches q r x v) :
    torusSq (q+2) (q+1) v = ‖x‖ₑ^2 := by
  rw [charge_as_energy q]
  have e (k : K q) :
      torusFourier (q+2) v k.val = coefficients G r x k :=
    h.2 k
  simp_rw [e]
  exact FluxNorm.energy_input G (radius q) (radius_pos q)
    (radius_weight q) (q+1) x

/-- Reality of the original Haar Fourier coefficients of a real L²
field. No pointwise smoothness of that field is required. -/
theorem weak_fourier_reality (v : E) (k : Fin (q+2) → ℤ) (i : Fin (q+2)) :
    (torusFourier (q+2) v (-k)) i = conj ((torusFourier (q+2) v k) i) := by
  let L : Velocity (q+2) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin (q+2) => ℂ) i
  have e (l : Fin (q+2) → ℤ) :
      (torusFourier (q+2) v l) i =
        ∫ x, UnitAddTorus.mFourier (-l) x * (v x i:ℂ) ∂M.μ := by
    unfold torusFourier
    change L (∫ x, UnitAddTorus.mFourier (-l) x • complexify (q+2) (v x) ∂M.μ) = _
    rw [← L.integral_comp_comm (O2PeriodicKineticCalibration.fourier_integrable (q+2) v l)]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul] <;> rfl
  rw [e,e,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [UnitAddTorus.mFourier_neg]

variable {ν : ℝ} {a : E}

private theorem path_zero_mode (p : LHPath M ν a) {t : ℝ} (ht : 0 ≤ t) :
    torusFourier (q+2) (p.1 t) 0 = 0 := by
  apply O2PeriodicKineticDecay.zero_mode_of_mean
  calc
    _ = ∫ x, p.2.raw t x ∂M.μ := integral_congr_ae (p.2.represents t ht)
    _ = 0 := p.2.mean rfl t ht

private theorem path_coeff_constraints (p : LHPath M ν a) {t : ℝ} (ht : 0 ≤ t) :
    ∀ k : K q, (∀ i,
      (torusFourier (q+2) (p.1 t) (G.reflect k).val) i =
        conj ((torusFourier (q+2) (p.1 t) k.val) i)) ∧
      ∑ i, (G.coord k i:ℂ)*(torusFourier (q+2) (p.1 t) k.val) i=0 := by
  intro k
  constructor
  · intro i
    exact weak_fourier_reality q (p.1 t) k.val i
  · have h := O2PeriodicModalTests.path_transverse p ht k.val
    let C : ℂ := (2*Real.pi:ℝ)
    have hC : C≠0 := by
      dsimp [C]
      exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero)
    have he : C * (∑ i, (G.coord k i:ℂ)*(torusFourier (q+2) (p.1 t) k.val) i)=0 := by
      rw [Finset.mul_sum]
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _
      simp [C,O2PeriodicGradientReadout.angular,O4PeriodicHalfLine.model,CriticalDuhamel.Periodic.model,
        FourierTrace.periodic,mul_assoc]
    exact (mul_eq_zero.mp he).resolve_left hC

/-- Slice representation at every finite-charge original time. -/
theorem midpoint_slice_exists (p : LHPath M ν a) {t : ℝ} (ht : 0 ≤ t)
    (hf : torusSq (q+2) (q+1) (p.1 t) < ⊤) :
    ∃ x : V q, Matches q r x (p.1 t) := by
  let g (k : K q) := torusFourier (q+2) (p.1 t) k.val
  have H := FluxNorm.energy_order G (radius q) (radius_pos q)
    (radius_weight q) (q+1) g
  rw [← charge_as_energy q (p.1 t)] at H
  have hg : MemLp (fun k : K q => G.m k^(r/2) • g k) 2 G.μ := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
    by_contra! hn
    have e := top_unique hn
    rw [e] at H
    exact hf.ne (by simpa using H.symm)
  obtain ⟨x,hx⟩ := FourierTrace.of_coefficients G r g hg
    (.of_forall (path_coeff_constraints q p ht))
  exact ⟨x,path_zero_mode q p ht,fun k =>
    (Measure.ae_count_iff.mp hx k).symm⟩

/-- The selected finite slice is defined everywhere, but only its
finite-charge values are used. Bad times are excluded by finite action. -/
def midpointSlice (p : LHPath M ν a) (t : ℝ) : V q :=
  if h : 0≤t ∧ torusSq (q+2) (q+1) (p.1 t)<⊤ then
    (midpoint_slice_exists q p h.1 h.2).choose else 0

theorem midpointSlice_matches (p : LHPath M ν a) {t : ℝ} (ht : 0≤t)
    (hf : torusSq (q+2) (q+1) (p.1 t)<⊤) :
    Matches q r (midpointSlice q p t) (p.1 t) := by
  rw [midpointSlice,dif_pos ⟨ht,hf⟩]
  exact (midpoint_slice_exists q p ht hf).choose_spec

/-- Truncate the actual unweighted physical coefficients before encoding
at the midpoint order. The cutoff is the existing native spectral band. -/
private def cutRaw (p : LHPath M ν a) (n : ℕ) (t : ℝ) (k : K q) :
    Velocity (q+2) :=
  if G.m k≤n then torusFourier (q+2) (p.1 t) k.val else 0

private theorem band_exists (p : LHPath M ν a) (n : ℕ) {t : ℝ} (ht : 0≤t) :
    ∃ x : V q, ∀ k : K q, coefficients G r x k = cutRaw q p n t k := by
  classical
  let g := cutRaw q p n t
  let F := (O4PeriodicReference.finite_band q n).toFinset
  have hg : MemLp (fun k : K q => G.m k^(r/2) • g k) 2 G.μ := by
    apply (memLp_two_iff_integrable_sq_norm
      (measurable_of_countable _).aestronglyMeasurable).mpr
    change Integrable (fun k : K q => ‖G.m k^(r/2) • g k‖^2) Measure.count
    apply integrable_count_iff.mpr
    apply summable_of_ne_finset_zero (s:=F)
    intro k hk
    have h : ¬ G.m k ≤ n := fun he =>
      hk ((O4PeriodicReference.finite_band q n).mem_toFinset.mpr he)
    simp [g,cutRaw,h]
  have hr : ∀ᵐ k ∂G.μ,
      (∀ i,g (G.reflect k) i=conj (g k i)) ∧
      ∑ i,(G.coord k i:ℂ)*g k i=0 := by
    apply Filter.Eventually.of_forall
    intro k
    have h := path_coeff_constraints q p ht k
    by_cases hk : G.m k ≤ n
    · simpa only [g,cutRaw,G.even,dif_pos hk,if_pos hk] using h
    · simp [g,cutRaw,G.even,hk]
  obtain ⟨x,hx⟩ := FourierTrace.of_coefficients G r g hg hr
  exact ⟨x,Measure.ae_count_iff.mp hx⟩

def midpointBand (p : LHPath M ν a) (n : ℕ) (t : ℝ) : V q :=
  if h : 0≤t then (band_exists q p n h).choose else 0

theorem midpointBand_read (p : LHPath M ν a) (n : ℕ) {t : ℝ}
    (ht : 0≤t) (k : K q) :
    coefficients G r (midpointBand q p n t) k = cutRaw q p n t k := by
  rw [midpointBand,dif_pos ht]
  exact (band_exists q p n ht).choose_spec k

private theorem band_point (p : LHPath M ν a) (n : ℕ) {t : ℝ} (ht : 0≤t)
    (k : K q) :
    O6PeriodicGraphLift.point q true k (midpointBand q p n t) =
      G.m k^(r/2) • cutRaw q p n t k := by
  have e := midpointBand_read q p n ht k
  change G.m k^(-r/2) •
    O6PeriodicGraphLift.point q true k (midpointBand q p n t) = _ at e
  have h := congrArg (fun w : Velocity (q+2) => G.m k^(r/2) • w) e
  rw [smul_smul,← Real.rpow_add (zero_lt_one.trans_le (G.one_le k)),
    show r/2+ -r/2=0 by ring,Real.rpow_zero,one_smul] at h
  exact h

theorem midpointBand_continuous (p : LHPath M ν a) (n : ℕ) :
    ContinuousOn (midpointBand q p n) (Ici 0) := by
  classical
  let F := (O4PeriodicReference.finite_band q n).toFinset
  apply O6PeriodicGraphLift.continuousOn_of_finite_modes q true F
  · intro t ht k hk
    have h : ¬ G.m k≤n := fun he =>
      hk ((O4PeriodicReference.finite_band q n).mem_toFinset.mpr he)
    rw [band_point q p n ht]
    simp [cutRaw,h]
  · intro k hk
    have h : G.m k≤n := (O4PeriodicReference.finite_band q n).mem_toFinset.mp hk
    apply ((O2PeriodicModalIntegrability.modal_continuous p k.val).const_smul
      (G.m k^(r/2))).congr
    intro t ht
    rw [band_point q p n ht,cutRaw,if_pos h]

/-- At every finite-charge time the measurable finite band is exactly
the native projection of the unique full weighted midpoint slice. -/
theorem midpointBand_eq_projection (p : LHPath M ν a) (n : ℕ)
    {t : ℝ} (ht : 0≤t) (hf : torusSq (q+2) (q+1) (p.1 t)<⊤) :
    midpointBand q p n t = P G n (midpointSlice q p t) := by
  apply O6PeriodicGraphLift.mode_ext q true r
  intro k
  rw [modeRead_apply,modeRead_apply,midpointBand_read q p n ht]
  have e := Measure.ae_count_iff.mp
    (multiplier_ae G (FourierTrace.cut G n) (midpointSlice q p t)) k
  unfold coefficients at *
  rw [e]
  have h := (midpointSlice_matches q p ht hf).2 k
  rw [modeRead_apply] at h
  change torusFourier (q+2) (p.1 t) k.val =
    G.m k^(-r/2) • (midpointSlice q p t).val k at h
  by_cases hk : G.m k≤n
  · simpa [cutRaw,FourierTrace.cut,hk] using h
  · simp [cutRaw,FourierTrace.cut,hk]

private theorem charge_aeMeasurable (p : LHPath M ν a) :
    AEMeasurable (fun t => torusSq (q+2) (q+1) (p.1 t)) halfMeasure := by
  unfold torusSq
  apply AEMeasurable.tsum
  intro k
  by_cases hk : k=0
  · simp [hk]
  · simp only [hk,if_false]
    have hc := (O2PeriodicModalIntegrability.modal_continuous p k).norm.pow 2
    exact ((continuousOn_const.mul hc).aestronglyMeasurable
      measurableSet_Ici).aemeasurable.ennreal_ofReal

/-- Finiteness of the actual normalized action implies finiteness
of the unnormalized fourth-power integral and of its midpoint
charge almost everywhere. -/
theorem action_finite_charge (hν : 0<ν) (p : LHPath M ν a)
    (hf : action M (torusSq (q+2) (q+1)) ν p.1 (Ici 0)<⊤) :
    (∫⁻ t, (torusSq (q+2) (q+1) (p.1 t))^2 ∂halfMeasure)<⊤ ∧
      ∀ᵐ t ∂halfMeasure, torusSq (q+2) (q+1) (p.1 t)<⊤ := by
  let f := fun t => (torusSq (q+2) (q+1) (p.1 t))^2
  let c := ENNReal.ofReal (ν^3)
  have hc : c≠0 := (ENNReal.ofReal_pos.mpr (pow_pos hν 3)).ne'
  have hc' : c≠⊤ := ENNReal.ofReal_ne_top
  change (∫⁻ t, f t / c ∂halfMeasure)<⊤ at hf
  have he : (∫⁻ t, f t ∂halfMeasure) =
      c * (∫⁻ t, f t / c ∂halfMeasure) := by
    rw [← lintegral_const_mul' c _ hc']
    apply lintegral_congr
    intro t
    rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel hc hc',mul_one]
  have hfin : (∫⁻ t, f t ∂halfMeasure)<⊤ := by
    rw [he]
    exact ENNReal.mul_lt_top hc'.lt_top hf
  refine ⟨hfin,?_⟩
  have hm : AEMeasurable f halfMeasure := (charge_aeMeasurable q p).pow_const 2
  filter_upwards [ae_lt_top' hm hfin.ne] with t ht
  by_contra! he
  have htop := top_unique he
  exact ht.ne (by simp [f,htop])

/-- Construct the actual L⁴ midpoint, not just pointwise membership.
Every Fourier coefficient is retained, and its fourth-power integral
is exactly the original unnormalized physical action. -/
theorem GGH_PERIODIC_MIDPOINT_OF_FINITE_ACTION (hν : 0<ν)
    (p : LHPath M ν a)
    (hf : action M (torusSq (q+2) (q+1)) ν p.1 (Ici 0)<⊤) :
    ∃ b : Mid q, MidpointMatches q b p.1 ∧
      (∀ᵐ t ∂halfMeasure, torusSq (q+2) (q+1) (p.1 t)=‖b t‖ₑ^2) := by
  obtain ⟨hi,hfinite⟩ := action_finite_charge q hν p hf
  have good : ∀ᵐ t ∂halfMeasure,
      0≤t ∧ torusSq (q+2) (q+1) (p.1 t)<⊤ :=
    (ae_restrict_mem measurableSet_Ici).and hfinite
  have meas : AEStronglyMeasurable (midpointSlice q p) halfMeasure := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (midpointBand_continuous q p n).aestronglyMeasurable measurableSet_Ici)
    filter_upwards [good] with t ht
    have he : (fun n => midpointBand q p n t) =
        fun n => P G n (midpointSlice q p t) := funext
      (fun n => midpointBand_eq_projection q p n ht.1 ht.2)
    rw [he]
    exact (scale G).strong _
  have normeq : ∀ᵐ t ∂halfMeasure,
      torusSq (q+2) (q+1) (p.1 t)=‖midpointSlice q p t‖ₑ^2 := by
    filter_upwards [good] with t ht
    exact matched_midpoint_charge q (midpointSlice_matches q p ht.1 ht.2)
  have hLp : MemLp (midpointSlice q p) 4 halfMeasure := by
    refine ⟨meas,?_⟩
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num : (4:ℝ≥0∞)≠0) (by norm_num : (4:ℝ≥0∞)≠⊤)).mpr
    have eq : (∫⁻ t, ‖midpointSlice q p t‖ₑ^(4:ℝ) ∂halfMeasure) =
        ∫⁻ t, (torusSq (q+2) (q+1) (p.1 t))^2 ∂halfMeasure := by
      apply lintegral_congr_ae
      filter_upwards [normeq] with t ht
      rw [ht,← pow_mul]
      norm_num [ENNReal.rpow_natCast]
    simpa using eq.trans_lt hi
  let b := hLp.toLp (midpointSlice q p)
  refine ⟨b,?_,?_⟩
  · filter_upwards [hLp.coeFn_toLp,good] with t he ht
    rw [he]
    exact midpointSlice_matches q p ht.1 ht.2
  · filter_upwards [hLp.coeFn_toLp,normeq] with t he ht
    rw [he]
    exact ht

/-- The periodic original-path lift with the physical finite action as
its only additional analytical hypothesis. The original L² datum is
the native decode of the given critical initial coordinate. -/
theorem GGH_PERIODIC_WEAK_GRAPH_LIFT_OF_FINITE_ACTION (hν : 0<ν)
    (x₀ : V q) (p : LHPath M ν (decodeL2 q s (by positivity) x₀))
    (hf : action M (torusSq (q+2) (q+1)) ν p.1 (Ici 0)<⊤) :
    ∃ x : Coordinate q,
      criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
        O4PeriodicGraph.heat q x₀ ∧
      ∀ t : ℝ, 0≤t → observe q hν x t=p.1 t := by
  obtain ⟨b,hb,_⟩ := GGH_PERIODIC_MIDPOINT_OF_FINITE_ACTION q hν p hf
  exact GGH_PERIODIC_WEAK_GRAPH_LIFT_OF_MIDPOINT q hν x₀ p b hb

theorem GGH_PERIODIC_STRICT_ADMISSION_OF_FINITE_ACTION (hν : 0<ν)
    (x₀ : V q) (p : LHPath M ν (decodeL2 q s (by positivity) x₀))
    (hf : action M (torusSq (q+2) (q+1)) ν p.1 (Ici 0)<⊤) :
    ∃ w : GGHRegularRepresentative (O4PeriodicGraph.product q hν)
      (O4PeriodicGraph.heat q) (O4PeriodicGraph.trace q)
      (O4PeriodicPhysicalData.smoothData q)
      (O4PeriodicPhysicalReference.PhysicalReference q hν), w.readout=x₀ := by
  obtain ⟨b,hb,_⟩ := GGH_PERIODIC_MIDPOINT_OF_FINITE_ACTION q hν p hf
  exact strict_admitted_of_midpoint q hν x₀ p b hb

#check @charge_as_energy
#check @matched_midpoint_charge
#check @midpointBand_continuous
#check @GGH_PERIODIC_MIDPOINT_OF_FINITE_ACTION
#check @GGH_PERIODIC_WEAK_GRAPH_LIFT_OF_FINITE_ACTION
#check @GGH_PERIODIC_STRICT_ADMISSION_OF_FINITE_ACTION

end
end AttackOnStokes.Bridges.O4PeriodicActionLift
