import Spine.Bridges.O3BesselNativeRate
import Spine.Bridges.CriticalPositiveContinuity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# O3.4: native positive-time Bessel trajectory

The existing continuous radial moments give each integer Bessel
weight by a finite polynomial expansion. The fixed physical
coefficient multiplier preserves continuity and the Hermitian /
transverse constraints. Local representatives are glued by L²
uniqueness. The normalized momentum rate supplies the derivative
via the closed graph of the Wiener decoding.

This is the native high-order time input to O3EuclideanMovingTests.
It does not realize the reference as an LH physical witness.
Candidate source, pending native validation.
-/
namespace AttackOnStokes.Bridges.O3NativeBesselTime

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace Topology ComplexConjugate
open D3_QFB.EnergyPath O3WeightedCompactCore O3BesselJetMultipliers
open O3BesselProjectedRate O3BesselNativeRate O3DecodedJetTrajectory

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private abbrev Model (d : ℕ) := FourierTrace.euclidean d
private abbrev rho (d : ℕ) := (CriticalMetric.physical (Model d) true).ρ

private theorem base_radial (d : ℕ) (z : Vec d) :
    base d z=1+rho d z^2 := by
  change 1+4*Real.pi^2*‖z‖^2=
    1+(Real.sqrt (1+4*Real.pi^2*‖z‖^2-1))^2
  have hp : 0≤4*Real.pi^2*‖z‖^2 := by positivity
  rw [Real.sq_sqrt (by linarith : 0≤1+4*Real.pi^2*‖z‖^2-1)]
  ring

/-- Polynomial reconstruction of all even Bessel weights from
the native continuous radial moments. -/
theorem polynomial_curve (d : ℕ) {l r : ℝ} (u : ℝ → Sol d)
    (hu : ∀ j, CriticalPositiveContinuity.Uniform
      (CriticalMetric.physical (Model d) true) j u l r) :
    ∀ m k : ℕ, ∃ w : Icc l r → Spectrum d, Continuous w ∧
      ∀ t, (fun z => w t z)=ᵐ[volume] fun z =>
        (weight d m z*rho d z^(2*k)) • (u t).val z := by
  intro m
  induction m with
  | zero =>
      intro k
      obtain ⟨w,_,cw,hw⟩ := hu (2*k)
      exact ⟨w,cw,fun t => by simpa [weight] using (hw t).2⟩
  | succ m ih =>
      intro k
      obtain ⟨w,cw,hw⟩ := ih k
      obtain ⟨v,cv,hv⟩ := ih (k+1)
      refine ⟨fun t => w t+v t,cw.add cv,?_⟩
      intro t
      filter_upwards [Lp.coeFn_add (w t) (v t),hw t,hv t] with z h h1 h2
      rw [h,h1,h2,← add_smul]
      congr 1
      change base d z^m*rho d z^(2*k)+base d z^m*rho d z^(2*(k+1)) =
        base d z^(m+1)*rho d z^(2*k)
      rw [pow_succ (base d z),show 2*(k+1)=2*k+2 by omega,
        pow_add,base_radial d z]
      ring

/-- Physical coefficients with an arbitrary nonnegative initial chart
order s, reweighted into any even Bessel chart. -/
theorem chart_curve (d : ℕ) {l r s : ℝ} (hs : 0≤s) (u : ℝ → Sol d)
    (hu : ∀ j, CriticalPositiveContinuity.Uniform
      (CriticalMetric.physical (Model d) true) j u l r) (m : ℕ) :
    ∃ w : Icc l r → Spectrum d, Continuous w ∧
      ∀ t, (fun z => w t z)=ᵐ[volume] fun z =>
        weight d m z • FourierTrace.coefficients (Model d) s (u t) z := by
  obtain ⟨v,cv,hv⟩ := polynomial_curve d u hu m 0
  let c (z : Vec d) := base d z^(-s/2)
  have hc : MemLp c ∞ volume := by
    refine memLp_top_of_bound
      (((base_continuous d).measurable.pow_const (-s/2)).aestronglyMeasurable) 1 ?_
    exact .of_forall fun z => by
      unfold c
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (base_pos d z).le _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (base_one d z) (by linarith)
  let L : ℝ →L[ℝ] CV d →L[ℝ] CV d := ContinuousLinearMap.lsmul ℝ ℝ
  let A := L.holderL volume ∞ 2 2 (hc.toLp c)
  refine ⟨fun t => A (v t),A.continuous.comp cv,?_⟩
  intro t
  filter_upwards [L.coeFn_holder (r:=2) (hc.toLp c) (v t),hc.coeFn_toLp,hv t]
    with z h h1 h2
  change L.holder 2 (hc.toLp c) (v t) z=_
  rw [h,h1,h2,pow_zero,mul_one]
  change c z • (weight d m z • (u t).val z)=
    weight d m z • (c z • (u t).val z)
  exact smul_comm _ _ _

/-- Reweighting the actual native coefficients preserves both reality
and transversality. -/
theorem chart_admissible (d m : ℕ) (s : ℝ) (u : Sol d) (q : Spectrum d)
    (read : (fun z => q z)=ᵐ[volume] fun z =>
      weight d m z • FourierTrace.coefficients (Model d) s u z) :
    q∈FourierTrace.solenoidal (Model d) := by
  filter_upwards [read,(Model d).reflect_ae read,u.property] with z h hneg hu
  have he : weight d m (-z)=weight d m z := by simp [weight,FourierTrace.euclidean]
  have hb : (Model d).m (-z)=(Model d).m z := (Model d).even z
  change (∀ i : Fin d,q (-z) i=conj (q z i)) ∧ ∑ i : Fin d,(z i:ℂ)*q z i=0
  rw [show q (-z)=weight d m (-z) • FourierTrace.coefficients (Model d) s u (-z)
    from hneg,h,he]
  constructor
  · intro i
    unfold FourierTrace.coefficients
    simp [hb,hu.1 i,Complex.real_smul]
  · unfold FourierTrace.coefficients
    simp only [smul_smul,PiLp.smul_apply,Complex.real_smul]
    have hz : ∑ i : Fin d,(z i:ℂ)*u.val z i=0 := hu.2
    simp_rw [mul_left_comm (↑(z _):ℂ),← Finset.mul_sum,hz,mul_zero]

section Canonical
variable (n : ℕ) {nu : ℝ} (hnu : 0<nu) (a : StokesSpectrum.H (CriticalEuclidean.M n))
variable (small : CriticalDomainBudget.euclideanD n *
  ‖CriticalMetric.Q (CriticalMetric.physical (CriticalEuclidean.M n) true) n a‖<nu)

local notation "d" => (n+2)
local notation "M" => (CriticalEuclidean.M n)

abbrev native := CriticalLifetime.velocity M true (SpatialFlux.Euclidean.B n) hnu a
def profile (t : ℝ) := FourierTrace.coefficients M ((n:ℝ)/2) (native n hnu a t)

/-- All chart representatives are selected from the original global
graph's positive-time radial moment family. -/
theorem chart_on_window (m : ℕ) {l r : ℝ} (hl : 0<l) (hlr : l≤r) :
    ∃ w : Icc l r → Spectrum d, Continuous w ∧
      ∀ t, (fun z => w t z)=ᵐ[volume] fun z => weight d m z • profile n hnu a t z :=
  chart_curve d (by positivity : 0≤(n:ℝ)/2) (native n hnu a)
    (fun j => CriticalPositiveContinuity.euclidean n hnu a small hl hlr j) m

private theorem exists_chart (m : ℕ) {t : ℝ} (ht : 0<t) :
    ∃ q : Sol d, (fun z => q.val z)=ᵐ[volume] fun z =>
      weight d m z • profile n hnu a t z := by
  obtain ⟨w,_,read⟩ := chart_on_window n hnu a small m ht le_rfl
  let q := w ⟨t,le_rfl,le_rfl⟩
  have he : (fun z => q z)=ᵐ[volume] fun z =>
      weight d m z • profile n hnu a t z := read ⟨t,le_rfl,le_rfl⟩
  exact ⟨⟨q,chart_admissible d m _ (native n hnu a t) q he⟩,he⟩

def chart (m : ℕ) (t : ℝ) : Sol d :=
  if ht : 0<t then (exists_chart n hnu a small m ht).choose else 0

theorem chart_ae (m : ℕ) {t : ℝ} (ht : 0<t) :
    (fun z => (chart n hnu a small m t).val z)=ᵐ[volume] fun z =>
      weight d m z • profile n hnu a t z := by
  rw [chart,dif_pos ht]
  exact (exists_chart n hnu a small m ht).choose_spec

theorem chart_continuous (m : ℕ) {l r : ℝ} (hl : 0<l) (hlr : l≤r) :
    ContinuousOn (fun t => (chart n hnu a small m t).val) (Icc l r) := by
  obtain ⟨w,cw,read⟩ := chart_on_window n hnu a small m hl hlr
  rw [continuousOn_iff_continuous_domRestrict]
  apply cw.congr
  intro t
  exact Lp.ext ((read t).trans
    (chart_ae n hnu a small m (hl.trans_le t.property.1)).symm)

theorem chart_raw (m : ℕ) {t : ℝ} (ht : 0<t) :
    raw d m (chart n hnu a small m t).val=ᵐ[volume] profile n hnu a t := by
  filter_upwards [chart_ae n hnu a small m ht] with z h
  unfold raw
  rw [h,smul_smul,inv_mul_cancel₀ (pow_ne_zero m (base_pos d z).ne'),one_smul]

abbrev targetChart := chart n hnu a small (d+2)
abbrev higherChart := chart n hnu a small (inputOrder d (d+2))
def ratePath (t : ℝ) : Spectrum d := rate d (d+2) nu (higherChart n hnu a small t).val

/-- The actual canonical graph in the O3 high Bessel chart has a
strong derivative at every strictly positive time. -/
theorem native_derivative {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun r => (targetChart n hnu a small r).val) (ratePath n hnu a small t) t := by
  let l := t/2
  let T := t+1
  have hl : 0<l := by dsimp [l]; linarith
  have hlt : l<t := by dsimp [l]; linarith
  have htr : t<T := by dsimp [T]; linarith
  have hwin := hlt.trans htr
  obtain ⟨F,R,_,cR,hF,hR,_,der⟩ :=
    CriticalCanonicalEvolution.euclidean n hnu a small hl hwin
  have wf : (fun z : Vec d => Mejor.Fourierman.fouriermanWave z.ofLp)=wave d := by
    funext z
    exact CriticalPhysical.wave_eq z
  rw [wf] at hR
  have st (r : ℝ) (hr : r∈Icc l T) :
      decodeL1 d (targetChart n hnu a small r).val=F r := by
    apply Lp.ext
    exact (decodeL1_ae d _).trans ((chart_raw n hnu a small (d+2)
      (hl.trans_le hr.1)).trans (hF r hr).symm)
  have rawH (r : ℝ) (hr : r∈Icc l T) :
      (fun z => F r z)=ᵐ[volume] raw d (inputOrder d (d+2)) (higherChart n hnu a small r).val :=
    (hF r hr).trans (chart_raw n hnu a small _ (hl.trans_le hr.1)).symm
  exact (lift_from_high_state d nu hwin F R
    (fun r => (targetChart n hnu a small r).val) (fun r => (higherChart n hnu a small r).val)
    cR (chart_continuous n hnu a small _ hl hwin.le) der st rawH hR
    t ⟨hlt.le,htr.le⟩).hasDerivAt (Icc_mem_nhds hlt htr)

/-- A derivative of a curve in the closed native solenoidal subspace
stays in that subspace. This retains the constraint for the time rate
without an independent spectral transversality hypothesis. -/
private theorem rate_mem {t : ℝ} (ht : 0<t) :
    ratePath n hnu a small t∈FourierTrace.solenoidal (Model d) := by
  have H := (native_derivative n hnu a small ht).tendsto_slope_zero
  apply (FourierTrace.closed (Model d)).mem_of_tendsto H
  exact .of_forall fun r =>
    (FourierTrace.solenoidal (Model d)).smul_mem r⁻¹
      ((FourierTrace.solenoidal (Model d)).sub_mem
        (targetChart n hnu a small (t+r)).property (targetChart n hnu a small t).property)

def rateChart (t : ℝ) : Sol d :=
  if ht : 0<t then ⟨ratePath n hnu a small t,rate_mem n hnu a small ht⟩ else 0

theorem rateChart_val {t : ℝ} (ht : 0<t) :
    (rateChart n hnu a small t).val=ratePath n hnu a small t := by
  simp [rateChart,ht]

/-- The exact high-order temporal input required by
O3EuclideanMovingTests, from the existing canonical small-data graph. -/
theorem native_positiveC1 :
    PositiveC1 d (targetChart n hnu a small) (rateChart n hnu a small) := by
  constructor
  · intro t ht
    rw [rateChart_val n hnu a small ht]
    exact native_derivative n hnu a small ht
  · intro t ht
    have hp : 0<t := ht
    let l := t/2
    let T := t+1
    have hl : 0<l := by dsimp [l]; linarith
    have hlt : l<t := by dsimp [l]; linarith
    have htr : t<T := by dsimp [T]; linarith
    have cc : ContinuousOn (ratePath n hnu a small) (Icc l T) :=
      (rate_continuous d (d+2) nu).comp_continuousOn
        (chart_continuous n hnu a small _ hl (hlt.trans htr).le)
    have ca := (cc t ⟨hlt.le,htr.le⟩).continuousAt (Icc_mem_nhds hlt htr)
    have eq : (fun r => (rateChart n hnu a small r).val)=ᶠ[𝓝 t] ratePath n hnu a small := by
      filter_upwards [Ioi_mem_nhds hp] with r hr
      exact rateChart_val n hnu a small hr
    exact (ca.congr_of_eventuallyEq eq).continuousWithinAt

/-- The decoded trajectory is the original canonical synthesized
velocity, after the actual real-part readout. The normalization is
not an abstract isomorphism carrying an unrelated trajectory. -/
theorem decoded_native {t : ℝ} (ht : 0<t) (x : Vec d) :
    decoded d (targetChart n hnu a small) t x =
      O3BesselJetReadout.realPart d
        (Mejor.Fourierman.fouriermanSynthesis volume id (profile n hnu a t) x) := by
  unfold decoded O3BesselJetReadout.realPoint
  rw [ContinuousLinearMap.comp_apply,physicalPoint_eq]
  congr 1
  unfold Mejor.Fourierman.fouriermanSynthesis
  apply integral_congr_ae
  filter_upwards [chart_raw n hnu a small (d+2) ht] with z h
  have E : symbol d none z • (targetChart n hnu a small t).val z =
      raw d (d+2) (targetChart n hnu a small t).val z := by
    unfold symbol angular raw
    rw [one_div,← Complex.ofReal_inv,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  rw [E,h]

end Canonical

#check @decoded_native
#check @chart_curve
#check @native_derivative
#check @native_positiveC1
end
end AttackOnStokes.Bridges.O3NativeBesselTime
