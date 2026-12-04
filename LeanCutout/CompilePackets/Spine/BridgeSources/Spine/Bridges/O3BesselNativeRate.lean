import Spine.Bridges.O3BesselProjectedRate
import Spine.Bridges.CriticalCoefficientTime
import Spine.Bridges.O3DecodedJetTrajectory

/-!
# O3.4: native normalized momentum and strong derivative transfer

The higher Bessel chart feeds the literal projected nonlinear rate
and the bounded viscous multiplier. Identify this rate with the
already registered physical Wiener momentum rate. For the target
order 2(d+2), the existing L¹ decoding map is continuous and injective.
Its reverse graph is closed; the native closed-graph derivative
transfer therefore recovers a strong Bessel derivative once the
continuous higher-order state readout has been constructed.

No independent time evolution or additional smoothness of a weak
trajectory is assumed. The construction of the continuous native
high-state family remains separate. Source candidate, uncompiled.
-/
namespace AttackOnStokes.Bridges.O3BesselNativeRate
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace Topology
open D3_QFB.EnergyPath O3WeightedCompactCore O3BesselJetMultipliers
open O3BesselProjectedRate
open Mejor.Fourierman

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem wpos (d m : ℕ) (z : Vec d) : 0<weight d m z :=
  pow_pos (base_pos d z) _

/-- Only the Laplacian, with the original 2π frequency, enters this
bounded map from the higher chart to the target chart. -/
def viscSymbol (d : ℕ) (nu : ℝ) (z : Vec d) : ℝ :=
  nu*‖wave d z‖^2 / (base d z^(d+2))

theorem viscSymbol_mem (d : ℕ) (nu : ℝ) :
    MemLp (viscSymbol d nu) ∞ volume := by
  apply memLp_top_of_bound _ |nu|
  · unfold viscSymbol
    exact (((wave_measurable d).norm.pow_const 2).const_mul nu |>.div
      ((base_continuous d).measurable.pow_const (d+2))).aestronglyMeasurable
  · filter_upwards with z
    unfold viscSymbol
    rw [norm_div,Real.norm_of_nonneg (pow_nonneg (base_pos d z).le _),
      norm_mul,Real.norm_eq_abs nu,Real.norm_of_nonneg (sq_nonneg _),
      div_le_iff₀ (pow_pos (base_pos d z) _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      ‖wave d z‖^2 ≤ base d z := by
        rw [wave_norm]
        change (2*Real.pi*‖z‖)^2≤1+4*Real.pi^2*‖z‖^2
        nlinarith
      _ ≤ base d z^(d+2) := by
        simpa only [pow_one] using
          pow_le_pow_right₀ (base_one d z) (show 1≤d+2 by omega)

def viscous (d : ℕ) (nu : ℝ) : Spectrum d →L[ℝ] Spectrum d :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E:=CV d)).holderL volume ∞ 2 2
    ((viscSymbol_mem d nu).toLp (viscSymbol d nu))

theorem viscous_ae (d m : ℕ) (nu : ℝ) (q : Spectrum d) :
    (fun z => viscous d nu q z)=ᵐ[volume] fun z =>
      weight d m z • ((nu*‖wave d z‖^2) • raw d (inputOrder d m) q z) := by
  let L : ℝ →L[ℝ] CV d →L[ℝ] CV d := ContinuousLinearMap.lsmul ℝ ℝ
  let c := (viscSymbol_mem d nu).toLp (viscSymbol d nu)
  filter_upwards [L.coeFn_holder (r:=2) c q,(viscSymbol_mem d nu).coeFn_toLp]
    with z h hc
  change L.holder 2 c q z = _
  rw [h,show c z=viscSymbol d nu z from hc]
  change viscSymbol d nu z • q z =
    weight d m z • ((nu*‖wave d z‖^2) • raw d (inputOrder d m) q z)
  unfold raw viscSymbol
  rw [smul_smul,smul_smul]
  congr 1
  change nu*‖wave d z‖^2/base d z^(d+2) =
    base d z^m*(nu*‖wave d z‖^2*(base d z^(m+d+2))⁻¹)
  rw [show m+d+2=m+(d+2) by omega,pow_add]
  field_simp [pow_ne_zero _ (base_pos d z).ne'] <;> ring

def rate (d m : ℕ) (nu : ℝ) (q : Spectrum d) : Spectrum d :=
  -viscous d nu q-convection d m q q

theorem rate_continuous (d m : ℕ) (nu : ℝ) : Continuous (rate d m nu) := by
  unfold rate
  exact (viscous d nu).continuous.neg.sub
    ((convection d m).continuous.clm_apply continuous_id)

/-- Identify the normalized rate with the existing physical Wiener
momentum rate, including pressure through the exact native projection. -/
theorem rate_ae (d m : ℕ) (nu : ℝ) (q : Spectrum d)
    (F : FreqL1 d) (rep : (fun z => F z)=ᵐ[volume] raw d (inputOrder d m) q) :
    (fun z => rate d m nu q z)=ᵐ[volume] fun z =>
      weight d m z • fouriermanMomentumRate volume (wave d) nu F z := by
  let f := raw d (inputOrder d m) q
  have hf := raw_mem d (inputOrder d m) q
  have formula := CriticalPhysical.rate_formula volume nu (wave d) f hf F rep
  filter_upwards [formula,viscous_ae d m nu q,convection_ae d m q q,
    Lp.coeFn_neg (viscous d nu q),
    Lp.coeFn_sub (-viscous d nu q) (convection d m q q)] with z h hv hc hn hs
  change (-viscous d nu q-convection d m q q) z = _
  rw [hs,hn,hv,hc,h]
  unfold weightedFlux
  rw [CriticalPressure.flux_eq volume hf hf (wave d) z]
  simp only [smul_neg,smul_add]
  abel

/-- Raw L¹ decoding of the fixed O3 target Bessel order. -/
abbrev decodeL1 (d : ℕ) : Spectrum d →L[ℝ] FreqL1 d := jetOne d none

theorem decodeL1_ae (d : ℕ) (q : Spectrum d) :
    (fun z => decodeL1 d q z)=ᵐ[volume] raw d (d+2) q := by
  filter_upwards [jetOne_ae d none q] with z h
  rw [show decodeL1 d q z=jetOne d none q z from rfl,h]
  unfold symbol angular raw
  rw [one_div,← Complex.ofReal_inv,RCLike.real_smul_eq_coe_smul (K:=ℂ)]

theorem decodeL1_injective (d : ℕ) : Function.Injective (decodeL1 d) := by
  intro u v h
  apply Lp.ext
  filter_upwards [decodeL1_ae d u,decodeL1_ae d v] with z hu hv
  -- Apply point evaluation to the equality of L¹ equivalence-class
  -- representatives only inside the common almost-everywhere set.
  have e' : raw d (d+2) u z=raw d (d+2) v z := hu.symm.trans (by rw [h]; exact hv)
  have he := congrArg (fun w : CV d => weight d (d+2) z • w) e'
  simpa only [raw,smul_smul,mul_inv_cancel₀ (wpos d (d+2) z).ne',one_smul] using he

/-- Exact decoding of the high-chart momentum rate, for the target
order used by the physical test construction. -/
theorem decode_rate (d : ℕ) (nu : ℝ) (q : Spectrum d)
    (F R : FreqL1 d)
    (f : (fun z => F z)=ᵐ[volume] raw d (inputOrder d (d+2)) q)
    (r : (fun z => R z)=ᵐ[volume] fouriermanMomentumRate volume (wave d) nu F) :
    decodeL1 d (rate d (d+2) nu q)=R := by
  apply Lp.ext
  filter_upwards [decodeL1_ae d (rate d (d+2) nu q),
    rate_ae d (d+2) nu q F f,r] with z h hr hR
  rw [h,hR]
  unfold raw
  rw [hr,smul_smul,inv_mul_cancel₀ (wpos d (d+2) z).ne',one_smul]

private def reverseGraph (d : ℕ) : Submodule ℝ (FreqL1 d × Spectrum d) :=
  ((decodeL1 d).comp (ContinuousLinearMap.snd ℝ (FreqL1 d) (Spectrum d)) -
    ContinuousLinearMap.fst ℝ (FreqL1 d) (Spectrum d)).ker

private theorem graph_iff (d : ℕ) (x : FreqL1 d) (y : Spectrum d) :
    (x,y)∈reverseGraph d ↔ decodeL1 d y=x := by
  simp [reverseGraph,sub_eq_zero]

/-- Transfer the native L¹ derivative to the exact high Bessel
coordinate via its closed single-valued inverse graph. Only
continuity of the already constructed high-chart rate is required. -/
theorem lift_on_window (d : ℕ) {s T : ℝ} (hT : s<T)
    (F R : ℝ → FreqL1 d) (q dq : ℝ → Spectrum d)
    (cR : ContinuousOn R (Icc s T)) (cdq : ContinuousOn dq (Icc s T))
    (der : ∀ t∈Icc s T,HasDerivWithinAt F (R t) (Icc s T) t)
    (state : ∀ t∈Icc s T,decodeL1 d (q t)=F t)
    (momentum : ∀ t∈Icc s T,decodeL1 d (dq t)=R t) :
    ∀ t∈Icc s T,HasDerivWithinAt q (dq t) (Icc s T) t := by
  have closed : IsClosed (reverseGraph d : Set (FreqL1 d × Spectrum d)) :=
    ContinuousLinearMap.isClosed_ker _
  have single {x : FreqL1 d} {y z : Spectrum d}
      (hy : (x,y)∈reverseGraph d) (hz : (x,z)∈reverseGraph d) : y=z :=
    decodeL1_injective d (((graph_iff d x y).mp hy).trans ((graph_iff d x z).mp hz).symm)
  exact CriticalCoefficientTime.liftDerivative (reverseGraph d) closed single
    hT F R q dq cR cdq der
    (fun t ht => (graph_iff d _ _).mpr (state t ht))
    (fun t ht => (graph_iff d _ _).mpr (momentum t ht))

/-- The window derivative of the native high state is no longer
an independent premise once a continuous higher-order state
has supplied the rate. -/
theorem lift_from_high_state (d : ℕ) (nu : ℝ) {s T : ℝ} (hT : s<T)
    (F R : ℝ → FreqL1 d) (q high : ℝ → Spectrum d)
    (cR : ContinuousOn R (Icc s T))
    (chigh : ContinuousOn high (Icc s T))
    (der : ∀ t∈Icc s T,HasDerivWithinAt F (R t) (Icc s T) t)
    (state : ∀ t∈Icc s T,decodeL1 d (q t)=F t)
    (rawHigh : ∀ t∈Icc s T,(fun z => F t z)=ᵐ[volume]
      raw d (inputOrder d (d+2)) (high t))
    (momentum : ∀ t∈Icc s T,(fun z => R t z)=ᵐ[volume]
      fouriermanMomentumRate volume (wave d) nu (F t)) :
    ∀ t∈Icc s T,HasDerivWithinAt q (rate d (d+2) nu (high t)) (Icc s T) t :=
  lift_on_window d hT F R q (fun t => rate d (d+2) nu (high t)) cR
    ((rate_continuous d (d+2) nu).comp_continuousOn chigh) der state
    (fun t ht => decode_rate d nu (high t) (F t) (R t) (rawHigh t ht) (momentum t ht))

#check @rate_ae
#check @decode_rate
#check @lift_from_high_state
end
end AttackOnStokes.Bridges.O3BesselNativeRate
