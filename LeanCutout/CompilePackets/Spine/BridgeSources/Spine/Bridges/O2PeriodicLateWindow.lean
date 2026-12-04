import Spine.Bridges.O2PeriodicKineticDecay

/-!
# O2: translated, path-dependent late-window relative work

Only a unit time interval on the original physical LH path is tested.
Its location may vary with the path, but the end times are uniformly
bounded. The weight vanishes at its left endpoint. No critical-energy
control of the preceding time prefix is assumed.

Uniform late kinetic depletion is received from the native Parseval
and weak-gradient proof chain, not supplied by the depletion hypothesis.
The remaining analytic inputs are the native finite-mode weighted
momentum identity on a translated interval and relative signed-work
depletion on such intervals. All cutoff limits use ENNReal.

Candidate source, not a native work-pass or final certification.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicLateWindow

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicKineticCalibration O2PeriodicKineticDecay

noncomputable section

def window (S : ℝ) : Set ℝ := Icc S (S+1)
def lateWindow (S : ℝ) : Set ℝ := Ioo (S+1/2) (S+1)

def weightedV (d q : ℕ) (S : ℝ) (F : Finset (Lattice d))
    (u : ℝ → Field (periodic d)) : ℝ :=
  ∫ t in window S, momentWeight q 1 (t-S) * finiteSq d (q+2) F (u t)

def weightedW (d q : ℕ) (S : ℝ) (F : Finset (Lattice d))
    (u : ℝ → Field (periodic d)) : ℝ :=
  ∫ t in window S, momentWeight q 1 (t-S) * signedWork d q F (u t)

theorem late_subset (S : ℝ) : lateWindow S ⊆ window S := by
  intro t ht
  change S+1/2 < t ∧ t < S+1 at ht
  exact ⟨by linarith [ht.1], ht.2.le⟩

/-- This records the actual finite Fourier identities on the original
trajectory, without requiring the chosen start S to be a good energy
restart or replacing the trajectory by a new weak path. -/
structure WindowBalance (d q : ℕ) (ν S : ℝ) (a : Field (periodic d))
    (p : LHPath (periodic d) ν a) : Prop where
  criticalIntegrable : ∀ F, IntegrableOn
    (fun t => finiteSq d (q+2) F (p.1 t)) (window S)
  weightedIntegrable : ∀ F, IntegrableOn
    (fun t => momentWeight q 1 (t-S) * finiteSq d (q+2) F (p.1 t)) (window S)
  rateIntegrable : ∀ F, IntegrableOn
    (fun t => momentRate q 1 (t-S) * finiteSq d q F (p.1 t)) (window S)
  workIntegrable : ∀ F, IntegrableOn
    (fun t => momentWeight q 1 (t-S) * signedWork d q F (p.1 t)) (window S)
  identity : ∀ F, finiteSq d q F (p.1 (S+1)) +
    2*ν*weightedV d q S F p.1 =
      (∫ t in window S, momentRate q 1 (t-S) * finiteSq d q F (p.1 t)) +
        weightedW d q S F p.1

def NativeWindowBalance (d q : ℕ) (ν : ℝ) : Prop :=
  ∀ (a : Field (periodic d)) (p : LHPath (periodic d) ν a) (S : ℝ),
    0 ≤ S → WindowBalance d q ν S a p

/-- The window and the cofinal enlarged cutoff may depend on the
individual original path. Only their horizon and the strictly positive
relative absorption margin need to be uniform. -/
def LateRelativeDepletion (d q : ℕ) (ν : ℝ) : Prop :=
  ∀ a : Field (periodic d), Admissible (periodic d) a →
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
      ∀ ε S₀ : ℝ, 0 < ε → 0 < S₀ →
        ∃ H : ℝ, S₀+1 ≤ H ∧
          ∀ p : LHPath (periodic d) ν a,
            ∃ S : ℝ, S₀ ≤ S ∧ S+1 ≤ H ∧
              ∀ F : Finset (Lattice d), ∃ G : Finset (Lattice d),
                F ⊆ G ∧ weightedW d q S G p.1 ≤ η*ν*weightedV d q S G p.1+ε

/-- Time-weighted absorption is local in time and uses only the
kinetic bound on the same unit interval. -/
theorem window_budget {d q : ℕ} {ν S κ : ℝ} {a : Field (periodic d)}
    {p : LHPath (periodic d) ν a} (hν : 0 < ν)
    (C : WindowBalance d q ν S a p)
    (kinetic : ∀ t ∈ window S, ‖p.1 t‖^2 ≤ κ)
    (F : Finset (Lattice d)) :
    ν*weightedV d q S F p.1 ≤ weightError q ν 1*κ+weightedW d q S F p.1 := by
  let E := weightError q ν 1*κ
  have he : 0 ≤ weightError q ν 1 := by unfold weightError; positivity
  have hi : IntegrableOn (fun _ : ℝ => E) (window S) := by
    unfold window
    exact integrableOn_const (by simp)
  have dom : ∀ᵐ t ∂volume.restrict (window S),
      momentRate q 1 (t-S) * finiteSq d q F (p.1 t) ≤
        ν*(momentWeight q 1 (t-S)*finiteSq d (q+2) F (p.1 t))+E := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht
    have hs : t-S ∈ Icc (0:ℝ) 1 := by
      change S ≤ t ∧ t ≤ S+1 at ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h := finite_absorption d q F (p.1 t) hν (by norm_num : 0<(1:ℝ)) hs
    have k := (native_bessel d (p.1 t) F).trans (kinetic t ht)
    calc
      _ ≤ ν * momentWeight q 1 (t-S)*finiteSq d (q+2) F (p.1 t) +
        weightError q ν 1*finiteSq d 0 F (p.1 t) := h
      _ ≤ _ := by
        dsimp only [E]
        rw [mul_assoc]
        exact add_le_add_left (mul_le_mul_of_nonneg_left k he) _
  have B := integral_mono_ae (C.rateIntegrable F)
    (((C.weightedIntegrable F).const_mul ν).add hi) dom
  have hconst : (∫ _ : ℝ in window S, E) = E := by
    unfold window
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      show S+1-S=1 by ring]
    simp
  rw [integral_add ((C.weightedIntegrable F).const_mul ν) hi,
    integral_const_mul,hconst] at B
  have h := C.identity F
  have pos := finiteSq_nonneg d q F (p.1 (S+1))
  change (∫ t in window S, momentRate q 1 (t-S) * finiteSq d q F (p.1 t)) ≤
    ν*weightedV d q S F p.1+E at B
  dsimp only [E] at B
  linarith only [B,h,pos]

theorem late_le_weighted {d q : ℕ} {ν S : ℝ} {a : Field (periodic d)}
    {p : LHPath (periodic d) ν a} (C : WindowBalance d q ν S a p)
    (F : Finset (Lattice d)) :
    halfWeight q*(∫ t in lateWindow S, finiteSq d (q+2) F (p.1 t)) ≤
      weightedV d q S F p.1 := by
  have dom : ∀ᵐ t ∂volume.restrict (lateWindow S),
      halfWeight q*finiteSq d (q+2) F (p.1 t) ≤
        momentWeight q 1 (t-S)*finiteSq d (q+2) F (p.1 t) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (lateWindow S) from measurableSet_Ioo)]
      with t ht
    have hx : (1/2 : ℝ) ≤ t-S := by
      change S+1/2 < t ∧ t < S+1 at ht
      linarith [ht.1]
    apply mul_le_mul_of_nonneg_right _ (finiteSq_nonneg d (q+2) F (p.1 t))
    unfold halfWeight momentWeight
    rw [div_one]
    exact pow_le_pow_left₀ (by norm_num) hx _
  have H := integral_mono_ae
    (((C.criticalIntegrable F).mono_set (late_subset S)).const_mul (halfWeight q))
    ((C.weightedIntegrable F).mono_set (late_subset S)) dom
  rw [integral_const_mul] at H
  have H' := setIntegral_mono_set (C.weightedIntegrable F)
    (show ∀ᵐ t ∂volume.restrict (window S),
        0 ≤ momentWeight q 1 (t-S)*finiteSq d (q+2) F (p.1 t) from by
      filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
        with t ht
      have ht' : 0 ≤ t-S := sub_nonneg.mpr ht.1
      exact mul_nonneg (pow_nonneg (div_nonneg ht' zero_le_one) _)
        (finiteSq_nonneg d (q+2) F (p.1 t)))
    (.of_forall fun _ h => late_subset S h)
  exact H.trans H'

/-- On one cutoff, relative signed work plus the small late kinetic
error imply the desired critical integral on the terminal half-window. -/
theorem late_finite_cap {d q : ℕ} {ν S κ η ε b : ℝ}
    {a : Field (periodic d)} {p : LHPath (periodic d) ν a}
    (hν : 0 < ν) (hη : η < 1)
    (C : WindowBalance d q ν S a p)
    (kinetic : ∀ t ∈ window S, ‖p.1 t‖^2 ≤ κ)
    (F : Finset (Lattice d))
    (work : weightedW d q S F p.1 ≤ η*ν*weightedV d q S F p.1+ε)
    (error : weightError q ν 1*κ+ε ≤ (1-η)*ν*halfWeight q*(b/2)) :
    (∫ t in lateWindow S, finiteSq d (q+2) F (p.1 t)) ≤ b/2 := by
  have h := window_budget hν C kinetic F
  have H : (1-η)*ν*weightedV d q S F p.1 ≤ weightError q ν 1*κ+ε := by
    linarith only [h,work]
  have hp : 0 < (1-η)*ν := mul_pos (sub_pos.mpr hη) hν
  have hh : 0 < halfWeight q := by unfold halfWeight; positivity
  apply le_of_mul_le_mul_left _ (mul_pos hp hh)
  calc
    _ = ((1-η)*ν)*(halfWeight q*
        (∫ t in lateWindow S, finiteSq d (q+2) F (p.1 t))) := by ring
    _ ≤ (1-η)*ν*weightedV d q S F p.1 :=
      mul_le_mul_of_nonneg_left (late_le_weighted C F) hp.le
    _ ≤ weightError q ν 1*κ+ε := H
    _ ≤ _ := error

theorem late_cofinal_cap {d q : ℕ} {ν S κ η ε b : ℝ}
    {a : Field (periodic d)} {p : LHPath (periodic d) ν a}
    (hν : 0 < ν) (hη : η < 1)
    (C : WindowBalance d q ν S a p)
    (kinetic : ∀ t ∈ window S, ‖p.1 t‖^2 ≤ κ)
    (work : ∀ F : Finset (Lattice d), ∃ G : Finset (Lattice d), F ⊆ G ∧
      weightedW d q S G p.1 ≤ η*ν*weightedV d q S G p.1+ε)
    (error : weightError q ν 1*κ+ε ≤ (1-η)*ν*halfWeight q*(b/2))
    (F : Finset (Lattice d)) :
    (∫ t in lateWindow S, finiteSq d (q+2) F (p.1 t)) ≤ b/2 := by
  obtain ⟨G,hFG,hG⟩ := work F
  exact (integral_mono_ae ((C.criticalIntegrable F).mono_set (late_subset S))
    ((C.criticalIntegrable G).mono_set (late_subset S))
    (.of_forall fun t => finiteSq_mono d (q+2) hFG (p.1 t))).trans
      (late_finite_cap hν hη C kinetic G hG error)

/-- Monotone limit for any measurable time window. No real conversion
of a possibly divergent critical Fourier sum occurs. -/
theorem full_window_cap {d m : ℕ} (u : ℝ → Field (periodic d)) (I : Set ℝ) (B : ℝ)
    (hi : ∀ F : Finset (Lattice d), IntegrableOn (fun t => finiteSq d m F (u t)) I)
    (cap : ∀ F : Finset (Lattice d), (∫ t in I, finiteSq d m F (u t)) ≤ B) :
    (∫⁻ t in I, torusSq d m (u t)) ≤ ENNReal.ofReal B := by
  classical
  let μ := volume.restrict I
  have hm (k : Lattice d) : AEMeasurable
      (fun t => ENNReal.ofReal (modeSq d m (u t) k)) μ := by
    have h : Integrable (fun t => modeSq d m (u t) k) μ := by
      simpa [finiteSq,μ] using hi ({k} : Finset (Lattice d))
    exact h.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  change (∫⁻ t, torusSq d m (u t) ∂μ) ≤ _
  simp_rw [torusSq_modes]
  rw [lintegral_tsum hm,ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  rw [← lintegral_finsetSum' F (fun k _ => hm k)]
  calc
    _ = ∫⁻ t, ENNReal.ofReal (finiteSq d m F (u t)) ∂μ := by
      apply lintegral_congr
      intro t
      exact (ENNReal.ofReal_sum_of_nonneg (fun k _ => modeSq_nonneg d m (u t) k)).symm
    _ = ENNReal.ofReal (∫ t, finiteSq d m F (u t) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi F)
        (.of_forall fun t => finiteSq_nonneg d m F (u t))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (cap F)

/-- A different late window for each trajectory still bounds the
native supremum of essential infima before the common horizon H. -/
theorem Q_le_of_path_windows {d m : ℕ} {ν H b : ℝ} {a : Field (periodic d)}
    (hb : 0 ≤ b)
    (cap : ∀ p : LHPath (periodic d) ν a,
      ∃ S : ℝ, 0 ≤ S ∧ S+1 ≤ H ∧
        (∫⁻ t in lateWindow S, torusSq d m (p.1 t)) ≤ ENNReal.ofReal (b/2)) :
    Q (periodic d) (torusSq d m) ν H a ≤ ENNReal.ofReal b := by
  unfold Q
  apply iSup_le
  intro p
  obtain ⟨S,hS,hH,hcap⟩ := cap p
  let μ := volume.restrict (Ioo (0:ℝ) H)
  let μ' := volume.restrict (lateWindow S)
  let f := fun t => torusSq d m (p.1 t)
  have sub : lateWindow S ⊆ Ioo (0:ℝ) H := by
    intro t ht
    change S+1/2 < t ∧ t < S+1 at ht
    exact ⟨by linarith [ht.1],ht.2.trans_le hH⟩
  have h : ∀ᵐ t ∂μ', essInf f μ ≤ f t :=
    (ae_essInf_le (f:=f) (μ:=μ)).filter_mono
      (ae_mono (Measure.restrict_mono sub le_rfl))
  have mass : μ' univ = ENNReal.ofReal (1/2 : ℝ) := by
    change (volume.restrict (lateWindow S)) univ = _
    rw [Measure.restrict_apply_univ,lateWindow,Real.volume_Ioo]
    congr 1
    ring
  have L : essInf f μ * ENNReal.ofReal (1/2:ℝ) ≤ ∫⁻ t, f t ∂μ' := by
    simpa only [lintegral_const,mass] using lintegral_mono_ae h
  have K : essInf f μ * ENNReal.ofReal (1/2:ℝ) ≤
      ENNReal.ofReal b * ENNReal.ofReal (1/2:ℝ) := by
    calc
      _ ≤ ENNReal.ofReal (b/2) := L.trans hcap
      _ = _ := by
        rw [← ENNReal.ofReal_mul hb]
        congr 1
        ring
  change essInf f μ ≤ ENNReal.ofReal b
  by_contra! hn
  exact (not_lt_of_ge K)
    (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr (by norm_num : 0<(1/2:ℝ))).ne'
      (by simp) hn)

/-- O2 in dimensions >=4, from the actual late-window nonlinear
hypothesis and native finite-mode calibration, without any control of
the earlier critical prefix. No kinetic-depletion premise is needed. -/
theorem O2_PERIODIC_ADMISSION_OF_LATE_RELATIVE_WORK
    (d : ℕ) (hd : 4 ≤ d) (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν)
    (calibration : NativeWindowBalance d (d-4) ν)
    (depletion : LateRelativeDepletion d (d-4) ν) :
    HilbertAdmission (periodic d) (torusSq d (d-2)) D ν := by
  intro a ha
  obtain ⟨η,_,hη,dep⟩ := depletion a ha
  let q := d-4
  let b : ℝ := (ν/(2*D))^2/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hsmall : ENNReal.ofReal b < criticalThreshold D ν := by
    unfold criticalThreshold
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    change (ν/(2*D))^2/2 < _
    nlinarith only [show 0 < (ν/(2*D))^2 by positivity]
  let A : ℝ := (1-η)*ν*halfWeight q*(b/2)
  have hA : 0 < A := by
    have hh : 0 < halfWeight q := by unfold halfWeight; positivity
    dsimp [A]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hη) hν) hh) (by positivity)
  let C₀ := weightError q ν 1
  have hC₀ : 0 < C₀ := by dsimp [C₀,weightError]; positivity
  let κ : ℝ := A/(2*C₀)
  let ε : ℝ := A/2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have herror : weightError q ν 1*κ+ε ≤ (1-η)*ν*halfWeight q*(b/2) := by
    change C₀*κ+ε ≤ A
    dsimp only [κ,ε]
    apply le_of_eq
    field_simp [hC₀.ne'] <;> ring
  obtain ⟨S₀,hS₀,kinetic⟩ := uniform_kinetic_depletion hν a κ hκ
  obtain ⟨H,hH,windows⟩ := dep ε S₀ hε hS₀
  have hH0 : 0 < H := by linarith
  have hm : q+2 = d-2 := by dsimp [q]; omega
  have full : ∀ p : LHPath (periodic d) ν a, ∃ S : ℝ, 0 ≤ S ∧ S+1 ≤ H ∧
      (∫⁻ t in lateWindow S, torusSq d (q+2) (p.1 t)) ≤ ENNReal.ofReal (b/2) := by
    intro p
    obtain ⟨S,hS,hSH,work⟩ := windows p
    have hS0 := hS₀.le.trans hS
    have C : WindowBalance d q ν S a p := calibration a p S hS0
    have K : ∀ t ∈ window S, ‖p.1 t‖^2 ≤ κ :=
      fun t ht => kinetic p t (hS.trans ht.1)
    refine ⟨S,hS0,hSH,?_⟩
    exact full_window_cap p.1 (lateWindow S) (b/2)
      (fun F => (C.criticalIntegrable F).mono_set (late_subset S))
      (late_cofinal_cap hν hη C K work herror)
  rw [hm] at full
  exact ⟨H,hH0,(Q_le_of_path_windows hb.le full).trans_lt hsmall⟩

#check @window_budget
#check @Q_le_of_path_windows
#check @O2_PERIODIC_ADMISSION_OF_LATE_RELATIVE_WORK

end
end AttackOnStokes.Bridges.O2PeriodicLateWindow
