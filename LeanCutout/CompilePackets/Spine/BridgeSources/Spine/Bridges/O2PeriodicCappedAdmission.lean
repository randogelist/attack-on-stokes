import Spine.Bridges.O2PeriodicMixedWork
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# O2: native capped admission receiver

Use a finite complement chosen from the actual lattice cap. Its kinetic
and dissipation readouts are the calibrated physical expressions.
Integrate the cap absorption and mixed-region bound on the same path
and window. The sole extra nonlinear premise of the final receiver is
CappedHighDepletion for a fixed arbitrary low band K >= 1.

Source candidate only. Neither the high depletion premise nor a
native compiler pass or final certification is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.O2PeriodicCappedAdmission

open MeasureTheory Set Filter Function
open scoped ENNReal Interval BigOperators InnerProductSpace Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicLateWindow O2PeriodicWindowBalance
open O2PeriodicKineticDefect O2PeriodicKineticDecay O2PeriodicCapComplement
open O2PeriodicCappedEnergyCore O2PeriodicCapCalibration O2PeriodicMixedShift
open O2PeriodicModalIntegrability O2PeriodicModalTests O2PeriodicConvectionReadout
open O2PeriodicTriadSwap O2PeriodicMixedWork

noncomputable section

def capCover (d : ℕ) (R : ℝ) : Finset (Lattice d) :=
  Classical.choose (exists_cap_cover d R)

theorem capCover_spec (d : ℕ) (R : ℝ) :
    ∀ k ∉ capCover d R,R ≤ waveRadius d k :=
  Classical.choose_spec (exists_cap_cover d R)

variable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}

def capE (p : LHPath (periodic d) ν a) (q : ℕ) (R t : ℝ) : ℝ :=
  correctedEnergy p q (R^q) (capCover d R) (capCoefficient d q R) t

def capD (p : LHPath (periodic d) ν a) (q : ℕ) (R t : ℝ) : ℝ :=
  correctedDissipation p q (R^q) (capCover d R) (capCoefficient d q R) t

def capW (p : LHPath (periodic d) ν a) (q : ℕ) (R t : ℝ) : ℝ :=
  correctedWork p q (capCover d R) (capCoefficient d q R) t

def capV (p : LHPath (periodic d) ν a) (q : ℕ) (R S : ℝ) : ℝ :=
  ∫ t in window S,weight q S t*capD p q R t

def mixedV (p : LHPath (periodic d) ν a) (q : ℕ) (R K S : ℝ) : ℝ :=
  ∫ t in window S,weight q S t*mixedCapWork d q R K (p.1 t)

def highV (p : LHPath (periodic d) ν a) (q : ℕ) (R K S : ℝ) : ℝ :=
  ∫ t in window S,weight q S t*highCapWork d q R K (p.1 t)

private theorem win_nonneg {S : ℝ} (hS : 0 ≤ S) :
    window S ⊆ Ici (0:ℝ) := fun _ h => hS.trans h.1

private theorem win_sub {S : ℝ} (hS : 0 ≤ S) :
    window S ⊆ Icc (0:ℝ) (S+1) := fun _ h => ⟨hS.trans h.1,h.2⟩

private theorem weight_nonneg (q : ℕ) {S t : ℝ} (ht : t ∈ window S) :
    0 ≤ weight q S t := by
  unfold weight momentWeight
  exact pow_nonneg (div_nonneg (sub_nonneg.mpr ht.1) zero_le_one) _

private theorem continuous_mul_on_window {S : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : IntegrableOn g (window S)) :
    IntegrableOn (fun t => f t*g t) (window S) := by
  have hs : S ≤ S+1 := by linarith
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs).1
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hs).2 hg).continuousOn_mul hf.continuousOn)

private theorem correction_continuous (p : LHPath (periodic d) ν a)
    (m : ℕ) (F : Finset (Lattice d)) (c : Lattice d → ℝ) :
    ContinuousOn (fun t => finiteCorrection d m F c (p.1 t)) (Ici 0) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [finiteCorrection]
  | insert k F hk ih =>
      simpa only [finiteCorrection,Finset.sum_insert hk] using
        (continuousOn_const.mul (modeSq_continuous p m k)).add ih

theorem capE_integrable (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) (R : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (capE p q R) (window S) := by
  unfold capE correctedEnergy
  exact ((kinetic_integrable p hν hS).const_mul _).sub
    (((correction_continuous p q (capCover d R) (capCoefficient d q R)).mono
      (win_nonneg hS)).integrableOn_Icc)

theorem capD_integrable (p : LHPath (periodic d) ν a)
    (q : ℕ) (R : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (capD p q R) (window S) := by
  unfold capD correctedDissipation
  exact (((p.2.finiteDissipation (S+1) (by linarith)).mono_set
    (win_sub hS)).const_mul _).sub
      (((correction_continuous p (q+2) (capCover d R) (capCoefficient d q R)).mono
        (win_nonneg hS)).integrableOn_Icc)

theorem capW_integrable (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) (R : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (capW p q R) (window S) := by
  unfold capW correctedWork finiteWorkCorrection
  exact (integrable_finsetSum (capCover d R) (fun k _ =>
    (modeWork_integrable p hν q k (S:=S) (T:=S+1) hS).const_mul
      (capCoefficient d q R k))).neg

theorem capE_nonneg (p : LHPath (periodic d) ν a) (q : ℕ)
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) : 0 ≤ capE p q R t := by
  have H := correctedEnergy_hasSum p q hR (capCover d R) (capCover_spec d R) ht
  simpa only [Finset.sum_empty,capE] using
    sum_le_hasSum (∅ : Finset (Lattice d))
      (fun k _ => capMode_nonneg d q 0 hR (p.1 t) k) H

theorem capD_sum_ae (p : LHPath (periodic d) ν a) (q : ℕ)
    {R : ℝ} (hR : 0 ≤ R) {S : ℝ} (hS : 0 ≤ S) :
    ∀ᵐ t ∂volume.restrict (window S),
      HasSum (dissMode d q R (p.1 t)) (capD p q R t) :=
  (correctedDissipation_hasSum p q hR (capCover d R) (capCover_spec d R)).filter_mono
    (ae_mono (Measure.restrict_mono (win_nonneg hS) le_rfl))

theorem capD_nonneg_ae (p : LHPath (periodic d) ν a) (q : ℕ)
    {R : ℝ} (hR : 0 ≤ R) {S : ℝ} (hS : 0 ≤ S) :
    ∀ᵐ t ∂volume.restrict (window S),0 ≤ capD p q R t := by
  filter_upwards [capD_sum_ae p q hR hS] with t ht
  simpa only [Finset.sum_empty] using
    sum_le_hasSum (∅ : Finset (Lattice d))
      (fun k _ => capMode_nonneg d q 2 hR (p.1 t) k) ht

/-- All integrals are of actual finite-cap physical quantities. -/
theorem cap_budget (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) {R S κ : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (kinetic : ∀ t ∈ window S,‖p.1 t‖^2 ≤ κ) :
    ν*capV p q R S+R^q*kineticDefect q S p ≤
      weightError q ν 1*κ+(∫ t in window S,weight q S t*capW p q R t) := by
  let C := weightError q ν 1*κ
  have hC : 0 ≤ weightError q ν 1 := by unfold weightError; positivity
  have hi : IntegrableOn (fun _ : ℝ => C) (window S) := by
    unfold window
    exact integrableOn_const (by simp)
  have he := continuous_mul_on_window (rate_continuous q S)
    (capE_integrable p hν q R hS)
  have hd := continuous_mul_on_window (weight_continuous q S)
    (capD_integrable p q R hS)
  have dom : ∀ᵐ t ∂volume.restrict (window S),
      rate q S t*capE p q R t ≤ ν*(weight q S t*capD p q R t)+C := by
    filter_upwards [capD_sum_ae p q hR hS,
      ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)] with t hD ht
    have ht0 := win_nonneg hS ht
    have hm : (∫ x,p.1 t x ∂(periodic d).μ)=0 :=
      (integral_congr_ae (p.2.represents t ht0)).trans (p.2.mean rfl t ht0)
    have hE := correctedEnergy_hasSum p q hR (capCover d R) (capCover_spec d R) ht0
    have hs : t-S ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have H := cap_absorption_of_sums d q hR hν hs (p.1 t)
      (‖p.1 t‖^2) (capE p q R t) (capD p q R t)
      (kinetic_modes_hasSum d (p.1 t) hm) hE hD
    exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left (kinetic t ht) hC) _)
  have H := integral_mono_ae he ((hd.const_mul ν).add hi) dom
  have hc : (∫ _ : ℝ in window S,C)=C := by
    unfold window
    rw [setIntegral_const,Measure.real_def,Real.volume_Icc,show S+1-S=1 by ring]
    simp
  rw [integral_add (hd.const_mul ν) hi,integral_const_mul,hc] at H
  have B := corrected_balance p hν q (R^q) (capCover d R) (capCoefficient d q R) hS
  have hpos := capE_nonneg p q hR (show 0 ≤ S+1 by linarith)
  change capE p q R (S+1)+2*ν*capV p q R S+R^q*kineticDefect q S p =
    (∫ t in window S,rate q S t*capE p q R t)+
    (∫ t in window S,weight q S t*capW p q R t) at B
  change (∫ t in window S,rate q S t*capE p q R t) ≤ ν*capV p q R S+C at H
  dsimp only [C] at H
  linarith only [B,H,hpos]

/-- Every mixed summand is continuous on the original nonnegative
time axis, since the finite-dimensional modal coefficients are. -/
theorem transfer_continuous (p : LHPath (periodic d) ν a) (x : Pair d) :
    ContinuousOn (fun t => transfer d (p.1 t) x) (Ici 0) := by
  have h₁ := modal_continuous p x.2
  have h₂ := modal_continuous p (x.1-x.2)
  have h₃ := modal_continuous p x.1
  have hF : ContinuousOn (fun t => forceTerm d (p.1 t) x.1 x.2) (Ici 0) := by
    unfold forceTerm
    exact (continuousOn_const.mul (continuousOn_const.inner h₁)).smul h₂
  unfold transfer
  exact continuousOn_const.mul (hF.inner h₃)

/-- Countable sums of measurable real functions are measurable,
including the masked sum that defines the actual mixed work. -/
theorem mixed_time_measurable (p : LHPath (periodic d) ν a)
    (q : ℕ) (R K : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    AEStronglyMeasurable (fun t => mixedCapWork d q R K (p.1 t))
      (volume.restrict (window S)) := by
  classical
  unfold mixedCapWork
  apply AEMeasurable.aestronglyMeasurable
  apply AEMeasurable.tsum
  intro x
  by_cases hx : mixedRegion d K x
  · simp only [hx,if_true]
    have hc : ContinuousOn (fun t => capDifference d q R (p.1 t) x) (Ici 0) := by
      unfold capDifference
      exact continuousOn_const.mul (transfer_continuous p x)
    exact ((hc.mono (win_nonneg hS)).integrableOn_Icc).aestronglyMeasurable.aemeasurable
  · simp [hx]

/-- Late mixed work has genuine time integrability, and the same cap
dissipation pays its entire signed upper bound. -/
theorem integrate_mixed (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) {R K S θ : ℝ} (hR : 1 ≤ R) (hS : 0 ≤ S) (hθ : 0 ≤ θ)
    (bound : ∀ᵐ t ∂volume.restrict (window S),
      ‖mixedCapWork d q R K (p.1 t)‖ ≤ θ*ν*capD p q R t) :
    IntegrableOn (fun t => mixedCapWork d q R K (p.1 t)) (window S) ∧
      mixedV p q R K S ≤ θ*ν*capV p q R S := by
  have hD := capD_integrable p q R hS
  have hm := (hD.const_mul (θ*ν)).mono'
    (mixed_time_measurable p q R K hS) bound
  refine ⟨hm,?_⟩
  have hwM := continuous_mul_on_window (weight_continuous q S) hm
  have hwD := continuous_mul_on_window (weight_continuous q S) hD
  have hdom : ∀ᵐ t ∂volume.restrict (window S),
      weight q S t*mixedCapWork d q R K (p.1 t) ≤ θ*ν*(weight q S t*capD p q R t) := by
    filter_upwards [bound,ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht htI
    have H := (le_abs_self (mixedCapWork d q R K (p.1 t))).trans ht
    calc
      _ ≤ weight q S t*(θ*ν*capD p q R t) :=
        mul_le_mul_of_nonneg_left H (weight_nonneg q htI)
      _ = _ := by ring
  have H := integral_mono_ae hwM (hwD.const_mul (θ*ν)) hdom
  rw [integral_const_mul] at H
  exact H

theorem integrated_split (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) {R K S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hm : IntegrableOn (fun t => mixedCapWork d q R K (p.1 t)) (window S)) :
    (∫ t in window S,weight q S t*capW p q R t) =
      mixedV p q R K S+highV p q R K S := by
  have heq : capW p q R =ᵐ[volume.restrict (window S)]
      (fun t => mixedCapWork d q R K (p.1 t)+highCapWork d q R K (p.1 t)) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht
    exact native_cap_split p q hR (capCover d R) (capCover_spec d R) K (win_nonneg hS ht)
  have hh : IntegrableOn (fun t => highCapWork d q R K (p.1 t)) (window S) := by
    apply ((capW_integrable p hν q R hS).sub hm).congr
    filter_upwards [heq] with t ht
    change capW p q R t-mixedCapWork d q R K (p.1 t)=_ 
    rw [ht,add_sub_cancel_left]
  -- Write the integral equality explicitly to preserve the same time mask.
  calc
    _ = ∫ t in window S,weight q S t*
        (mixedCapWork d q R K (p.1 t)+highCapWork d q R K (p.1 t)) := by
      apply integral_congr_ae
      filter_upwards [heq] with t ht
      rw [ht]
    _ = _ := by
      simp only [mul_add,mixedV,highV]
      exact integral_add
        (continuous_mul_on_window (weight_continuous q S) hm)
        (continuous_mul_on_window (weight_continuous q S) hh)

/-- The calibrated weighted cap controls the full capped charge on
the terminal half-window. -/
theorem late_charge_of_capV (p : LHPath (periodic d) ν a)
    (q : ℕ) {R S b : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (bound : capV p q R S ≤ halfWeight q*(b/2)) :
    (∫⁻ t in lateWindow S,cappedCharge d q R (p.1 t)) ≤ ENNReal.ofReal (b/2) := by
  have hD := capD_integrable p q R hS
  have hd := capD_nonneg_ae p q hR hS
  have hdlate := hd.filter_mono (ae_mono (Measure.restrict_mono (late_subset S) le_rfl))
  have hwD := continuous_mul_on_window (weight_continuous q S) hD
  have hdom : ∀ᵐ t ∂volume.restrict (lateWindow S),
      halfWeight q*capD p q R t ≤ weight q S t*capD p q R t := by
    filter_upwards [hdlate,ae_restrict_mem (show MeasurableSet (lateWindow S) from measurableSet_Ioo)]
      with t ht htI
    apply mul_le_mul_of_nonneg_right _ ht
    unfold halfWeight weight momentWeight
    rw [div_one]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [htI.1]) _
  have h1 := integral_mono_ae ((hD.mono_set (late_subset S)).const_mul (halfWeight q))
    (hwD.mono_set (late_subset S)) hdom
  rw [integral_const_mul] at h1
  have h2 := setIntegral_mono_set hwD
    (show ∀ᵐ t ∂volume.restrict (window S),0 ≤ weight q S t*capD p q R t from by
      filter_upwards [hd,ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
        with t ht htI
      exact mul_nonneg (weight_nonneg q htI) ht)
    (.of_forall fun _ h => late_subset S h)
  have hp : 0 < halfWeight q := by unfold halfWeight; positivity
  have H : (∫ t in lateWindow S,capD p q R t) ≤ b/2 :=
    le_of_mul_le_mul_left ((h1.trans h2).trans bound) hp
  have sub : lateWindow S ⊆ Ici (0:ℝ) := (late_subset S).trans (win_nonneg hS)
  have heq := (cappedCharge_eq_corrected_ae p q hR (capCover d R) (capCover_spec d R)).filter_mono
    (ae_mono (Measure.restrict_mono sub le_rfl))
  calc
    _ = ∫⁻ t in lateWindow S,ENNReal.ofReal (capD p q R t) := lintegral_congr_ae heq
    _ = ENNReal.ofReal (∫ t in lateWindow S,capD p q R t) :=
      (ofReal_integral_eq_lintegral_ofReal (hD.mono_set (late_subset S)) hdlate).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal H

/-- Remaining genuine nonlinear premise: a common finite horizon,
path-dependent late unit windows, and cofinal caps with a common
relative margin. The defect is the original weighted kinetic defect.
No claim of critical trace smallness is embedded in the definition. -/
def CappedHighDepletion (d q : ℕ) (ν K : ℝ) : Prop :=
  ∀ a : Field (periodic d),Admissible (periodic d) a →
    ∃ η : ℝ,0 ≤ η ∧ η < 1 ∧
      ∀ ε S₀ : ℝ,0 < ε → 0 < S₀ →
        ∃ H : ℝ,S₀+1 ≤ H ∧
          ∀ p : LHPath (periodic d) ν a,
            ∃ S : ℝ,S₀ ≤ S ∧ S+1 ≤ H ∧
              ∀ R₀ : ℝ,1 ≤ R₀ → ∃ R : ℝ,R₀ ≤ R ∧
                highV p q R K S-R^q*kineticDefect q S p ≤ η*ν*capV p q R S+ε

theorem O2_PERIODIC_ADMISSION_OF_CAPPED_HIGH_DEPLETION
    (d : ℕ) (hd : 4 ≤ d) (D ν K : ℝ) (hD : 0 < D) (hν : 0 < ν)
    (hK : 1 ≤ K) (depletion : CappedHighDepletion d (d-4) ν K) :
    HilbertAdmission (periodic d) (torusSq d (d-2)) D ν := by
  intro a ha
  obtain ⟨η,hη0,hη,dep⟩ := depletion a ha
  let q := d-4
  let θ : ℝ := (1-η)/2
  let b : ℝ := (ν/(2*D))^2/2
  let A : ℝ := (1-θ-η)*ν*halfWeight q*(b/2)
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hmarg : 0 < 1-θ-η := by dsimp [θ]; linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hhalf : 0 < halfWeight q := by unfold halfWeight; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hsmall : ENNReal.ofReal b < criticalThreshold D ν := by
    unfold criticalThreshold
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    change (ν/(2*D))^2/2 < _
    nlinarith only [show 0 < (ν/(2*D))^2 by positivity]
  let C := weightError q ν 1
  have hC : 0 < C := by dsimp [C,weightError]; positivity
  let κ : ℝ := A/(2*C)
  let ε : ℝ := A/2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have herror : C*κ+ε=A := by dsimp [κ,ε]; field_simp [hC.ne'] <;> ring
  obtain ⟨S₁,hS₁,kin⟩ := uniform_kinetic_depletion hν a κ hκ
  obtain ⟨S₂,hS₂,mix⟩ := fixed_band_uniform_absorption (a:=a) hν q hK hθ
  let S₀ := max S₁ S₂
  have hS₀ : 0 < S₀ := hS₁.trans_le (le_max_left _ _)
  obtain ⟨H,hH,windows⟩ := dep ε S₀ hε hS₀
  have hH0 : 0 < H := by linarith
  have hm : q+2=d-2 := by dsimp [q]; omega
  have full : ∀ p : LHPath (periodic d) ν a,∃ S : ℝ,0 ≤ S ∧ S+1 ≤ H ∧
      (∫⁻ t in lateWindow S,torusSq d (q+2) (p.1 t)) ≤ ENNReal.ofReal (b/2) := by
    intro p
    obtain ⟨S,hS,hSH,work⟩ := windows p
    have hS0 := hS₀.le.trans hS
    refine ⟨S,hS0,hSH,?_⟩
    apply full_window_of_cofinal_caps p.1 (lateWindow S) (b/2) (by positivity)
    · intro F
      exact ((finiteSq_continuous p (q+2) F).mono (win_nonneg hS0)).integrableOn_Icc.mono_set
        (late_subset S)
    · intro R₀ hR₀
      obtain ⟨R,hR,high⟩ := work R₀ hR₀
      have hR1 := hR₀.trans hR
      have hRpos := zero_le_one.trans hR1
      have Kinetic : ∀ t ∈ window S,‖p.1 t‖^2 ≤ κ :=
        fun t ht => kin p t ((le_max_left S₁ S₂).trans (hS.trans ht.1))
      have Mixed : ∀ᵐ t ∂volume.restrict (window S),
          ‖mixedCapWork d q R K (p.1 t)‖ ≤ θ*ν*capD p q R t := by
        filter_upwards [capD_sum_ae p q hRpos hS0,
          ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)] with t ht htI
        exact mix p t R (capD p q R t)
          ((le_max_right S₁ S₂).trans (hS.trans htI.1)) hR1 ht
      obtain ⟨mi,mb⟩ := integrate_mixed p hν q hR1 hS0 hθ.le Mixed
      have bal := cap_budget p hν q hRpos hS0 Kinetic
      rw [integrated_split p hν q hRpos hS0 mi] at bal
      have cap := absorb_with_defect bal mb high
      change (1-θ-η)*ν*capV p q R S ≤ C*κ+ε at cap
      rw [herror] at cap
      have Hcap : capV p q R S ≤ halfWeight q*(b/2) :=
        le_of_mul_le_mul_left cap (mul_pos hmarg hν)
      exact ⟨R,hR,late_charge_of_capV p q hRpos hS0 Hcap⟩
  rw [hm] at full
  exact ⟨H,hH0,(Q_le_of_path_windows hb.le full).trans_lt hsmall⟩

#check @cap_budget
#check @integrate_mixed
#check @integrated_split
#check @late_charge_of_capV
#check @O2_PERIODIC_ADMISSION_OF_CAPPED_HIGH_DEPLETION

end
end AttackOnStokes.Bridges.O2PeriodicCappedAdmission
