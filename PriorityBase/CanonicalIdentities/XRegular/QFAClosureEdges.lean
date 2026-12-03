import XRegular.QNSED
import XRegular.QFAComparisonEdges

/-! Conditional closure of the registered QFA3 root using its physical
edges. Keep the direct native, clause-level merged, full periodic recovery
and QNSED obstruction-transfer routes separate. All analytic bridge
hypotheses are explicit; no axiom and no change of the frozen root. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory MethbokeAddon QuasiFeffermanA
open PhysicalRoot QFA.Representation
open scoped ENNReal Interval Topology ContDiff

noncomputable section

/-- U05 / M01: exact native existence, not just a bounded approximating
family. The zero-datum case is already supplied by the existing root. -/
def WeakExistence3 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum, a.val ≠ 0 →
    ∃ u G, LerayHopf ν a.val u G

def Comparison3 : Prop :=
  ∀ ν (hν : 0 < ν), H1WindowWeakComparison hν

def SubcriticalDatum (ν : ℝ) (d : PhysicalH1Sigma) : Prop :=
  velocityEnergy (d.val 0) * gradientEnergy (fun j => d.val j.succ) <
    productThreshold restartParameter ν

/-- R01: uniform exact H¹ restart cover of the original path, starting
from the already subcritical datum at elapsed time zero. -/
def RestartCover3 : Prop :=
  ∀ ν (hν : 0 < ν) (d : PhysicalH1Sigma), SubcriticalDatum ν d →
    ∀ u G, LerayHopf ν (d.val 0) u G →
      ∃ h > (0 : ℝ), ∃ M : ℝ, 0 ≤ M ∧
        ∀ s ≥ (0 : ℝ), EnergyStart ν u G s ∧
          ∃ (e : PhysicalH1Sigma) (w : H1MildWindow hν e),
            e.val 0 = u s ∧ ‖e‖ ≤ M ∧ w.duration = h ∧
            ∀ t : Icc (0 : ℝ) w.duration,
              u (s + t.val) = (w.path.val.1 t).val 0

/-- R02: the exact dissipative balance and the every-competitor future
quantifier at positive elapsed times, with the original gradient. -/
def SubcriticalEnergyFuture3 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ d : PhysicalH1Sigma, SubcriticalDatum ν d →
    ∀ u G, LerayHopf ν (d.val 0) u G → ∀ δ : ℝ, 0 < δ →
      TailEnergyEquality ν u G δ ∧ UniqueFuture ν u G δ

/-- S03: actual local joint smooth readout on the OPEN positive-time
interval of a mild window. The Fourierman adapter must supply this
contract, including the native pressure gauge. -/
def LocalSmoothWindow3 : Prop :=
  ∀ ν (hν : 0 < ν) (d : PhysicalH1Sigma) (w : H1MildWindow hν d),
    ∃ (v : SingularClosure.Velocity) (p : SingularClosure.Pressure),
      ContDiffOn ℝ ∞ (fun z : ℝ × Space => v z.1 z.2)
        {z | 0 < z.1 ∧ z.1 < w.duration} ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2)
        {z | 0 < z.1 ∧ z.1 < w.duration} ∧
      (∀ t ∈ Ioo (0 : ℝ) w.duration, ∀ x : Space,
        SingularClosure.divergence (v t) x = 0 ∧
        SingularClosure.timeDerivative v t x + SingularClosure.convection (v t) x +
          SingularClosure.gradient (p t) x = ν • SingularClosure.laplacian (v t) x) ∧
      (∀ t ∈ Ioo (0 : ℝ) w.duration, p t 0 = 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) w.duration,
        (⇑(vel w t)) =ᵐ[volume] v t

/-- S04: the glued positive-time smooth representative of the original
subcritical weak trajectory. No regularity is demanded at elapsed zero. -/
def SubcriticalSmooth3 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ d : PhysicalH1Sigma, SubcriticalDatum ν d →
    ∀ u G, LerayHopf ν (d.val 0) u G → ∀ δ : ℝ, 0 < δ →
      HasSmoothTail ν u δ

structure ContinuationEdges : Prop where
  restart : Comparison3 → RestartCover3
  energyFuture : RestartCover3 → C05Kinetic → Comparison3 →
    SubcriticalEnergyFuture3
/-- R01 receiving edge, now supplied by the actual elapsed-zero
calibrated recurrence in QFACalibratedContinuation. -/
theorem edge_R01 : Comparison3 → RestartCover3 := by
  intro cmp ν hν d small u G hu
  exact subcritical_uniform_restart_cover hν (cmp ν hν) d small hu

/-- R02 uses exactly the matched native windows. The kinetic identity
is still the C05 hypothesis; no new energy equality is postulated.
Actual weak-gradient uniqueness transports dissipation from the mild
graph to the original G, and the uniform recurrence joins the intervals. -/
theorem edge_R02 : RestartCover3 → C05Kinetic → Comparison3 →
    SubcriticalEnergyFuture3 := by
  intro cover kinetic cmp ν hν d small u G hu δ hδ
  obtain ⟨h,hh,M,hM,windows⟩ := cover ν hν d small u G hu
  have localEnergy : ∀ s ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) h,
      velocityEnergy (u (s+t)) +
        2*ν*(∫ q in s..s+t, gradientEnergy (G q)) = velocityEnergy (u s) := by
    intro s hs t ht
    rcases eq_or_lt_of_le ht.1 with hzero | hp
    · subst t
      simp
    obtain ⟨start,e,w,he,_,wh,agree⟩ := windows s hs
    have ht' : t ∈ Icc (0 : ℝ) w.duration := ⟨ht.1,by simpa only [wh] using ht.2⟩
    have hkin := kinetic ν hν e w t ⟨hp,ht'.2⟩
    have shifted := hu.timeTranslate hs start
    have grads := shifted.spatial_weak_gradient w.duration w.duration_pos
    rw [restrict_Ioo_eq_restrict_Ioc] at grads
    have intEq : (∫ q in (0 : ℝ)..t, gradientEnergy (grad w q)) =
        ∫ q in s..s+t, gradientEnergy (G q) := by
      calc
        _ = ∫ q in (0 : ℝ)..t, gradientEnergy (G (q+s)) := by
          apply intervalIntegral.integral_congr_ae_restrict
          rw [uIoc_of_le ht'.1]
          have gr := ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Ioc (le_refl 0) ht'.2) grads
          filter_upwards [gr,ae_restrict_mem measurableSet_Ioc] with q hg hq
          have hq' : q ∈ Icc 0 w.duration := ⟨hq.1.le,hq.2.trans ht'.2⟩
          change SpatialWeakGradient (u (q+s)) (G (q+s)) at hg
          have hv : u (q+s) = (w.path.val.1 ⟨q,hq'⟩).val 0 := by
            simpa only [add_comm q s] using agree ⟨q,hq'⟩
          rw [hv] at hg
          have hgrad := spatialWeakGradient_unique hg (physicalH1Sigma_weakGradient _)
          change gradientEnergy (fun j => (restartWindowState w.path q).val j.succ) =
            gradientEnergy (G (q+s))
          rw [restartWindowState,dif_pos hq',hgrad]
        _ = _ := by
          rw [intervalIntegral.integral_comp_add_right
            (f := fun q => gradientEnergy (G q)) s,zero_add,add_comm t s]
    have hv : vel w t = u (s+t) := by
      change (restartWindowState w.path t).val 0 = u (s+t)
      rw [restartWindowState,dif_pos ht']
      exact (agree ⟨t,ht'⟩).symm
    rw [hv,intEq,he] at hkin
    exact hkin
  refine ⟨tailEnergyEquality_of_uniform_local_energy hh hδ.le hu localEnergy,?_⟩
  apply uniqueFuture_of_uniform_restart_cover hν (cmp ν hν) hh hδ.le hu
  intro s hs
  obtain ⟨_,e,w,he,_,wh,agree⟩ := windows s hs
  exact ⟨e,w,he,wh,agree⟩

/-- The two continuation implications are constructed without assuming
the mild kinetic identity or finite-window comparison themselves. -/
theorem nativeContinuationEdges : ContinuationEdges :=
  ⟨edge_R01,edge_R02⟩

/-- S04 is deliberately a separate edge, since merged smooth recovery
does not need native Fourierman gluing. -/
def SmoothGluing3 : Prop :=
  RestartCover3 → LocalSmoothWindow3 → SubcriticalSmooth3

/-- T01. The two native tail clauses have exactly the original H¹ data,
viscosity, weak path and elapsed start. -/
theorem edge_subcritical_tails (ef : SubcriticalEnergyFuture3)
    (smooth : SubcriticalSmooth3) :
    ∀ ν : ℝ, 0 < ν → SubcriticalH1Tails ν := by
  intro ν hν d hd u G hu δ hδ
  obtain ⟨he,hf⟩ := ef ν hν d hd u G hu δ hδ
  exact ⟨smooth ν hν d hd u G hu δ hδ, he, hf⟩

/-- T02/A0: invoke the existing native root assembler. -/
theorem edge_native_root (existsPath : WeakExistence3)
    (ef : SubcriticalEnergyFuture3) (smooth : SubcriticalSmooth3) :
    PhysicalRoot.QuasiFeffermanA :=
  physicalQFA_of_subcriticalH1_tails existsPath (edge_subcritical_tails ef smooth)

/-- M02, after the ORIGINAL sharp physical cutoff. -/
def SharpEnergyFuture3 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum, a.val ≠ 0 →
    ∀ u G, LerayHopf ν a.val u G → ∀ δ, cutoff ν a.val < δ →
      TailEnergyEquality ν u G δ ∧ UniqueFuture ν u G δ

/-- M03. The smooth provider may depend on the exact supplied path and
strict restart time. This is intentionally independent of the way the
energy and future clauses were established. -/
def SharpSmooth3 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum, a.val ≠ 0 →
    ∀ u G, LerayHopf ν a.val u G → ∀ δ, cutoff ν a.val < δ →
      HasSmoothTail ν u δ

/-- The native restart translates E/F without requiring smooth readout.
This is the energy and uniqueness part of tails_of_elapsed_time. -/
theorem edge_energyFuture_at_cutoff (ef : SubcriticalEnergyFuture3) :
    SharpEnergyFuture3 := by
  intro ν hν a ha u G hu δ hδ
  obtain ⟨r, hr⟩ := restart_before_physical_cutoff hν ha hu
  have hshift := r.shifted_leray_hopf
  rw [← r.datum_velocity] at hshift
  obtain ⟨he,hf⟩ := ef ν hν r.datum r.datum_small_product _ _ hshift (δ-r.time)
    (sub_pos.mpr (hr.trans hδ))
  refine ⟨?_,?_⟩
  · intro t ht
    have h := he (t-r.time) (sub_le_sub_right ht r.time)
    simpa only [QFA.Endpoints.Restart.timeTranslate, intervalIntegral.integral_comp_add_right
      (f := fun q => ∑ j : Fin 3, ‖G q j‖ ^ 2), sub_add_cancel] using h
  · unfold UniqueFuture at *
    simpa only [QFA.Endpoints.Restart.timeTranslate, sub_add_cancel,
      add_right_comm (δ-r.time) _ r.time] using hf

/-- Native smoothness follows at the strict cutoff via the original
elapsed-time translation, with E/F already available. -/
theorem edge_smooth_at_cutoff (ef : SubcriticalEnergyFuture3)
    (smooth : SubcriticalSmooth3) : SharpSmooth3 := by
  intro ν hν a ha u G hu δ hδ
  obtain ⟨r, hr⟩ := restart_before_physical_cutoff hν ha hu
  have hshift := r.shifted_leray_hopf
  rw [← r.datum_velocity] at hshift
  obtain ⟨hs,he,hf⟩ := edge_subcritical_tails ef smooth ν hν
    r.datum r.datum_small_product _ _ hshift (δ-r.time) (sub_pos.mpr (hr.trans hδ))
  exact (tails_of_elapsed_time r.time_pos.le (hr.trans hδ) hs he hf).1

/-- M04/M06: combine distinct providers for the three exact clauses.
The existing equivalence restores zero data and translated LH membership.
This does not require the full periodic paired-future record. -/
theorem edge_clause_root (existsPath : WeakExistence3)
    (ef : SharpEnergyFuture3) (smooth : SharpSmooth3) :
    PhysicalRoot.QuasiFeffermanA := by
  apply physicalQFA_iff_nonzero_tails.mpr
  intro ν hν a ha
  refine ⟨existsPath ν hν a ha, ?_⟩
  intro u G hu δ hδ
  obtain ⟨he,hf⟩ := ef ν hν a ha u G hu δ hδ
  exact ⟨smooth ν hν a ha u G hu δ hδ, he, hf.2⟩

/-- The native alternative in the existing hybrid per-path assembler. -/
def NativeCover3 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum, a.val ≠ 0 →
    ∀ u G, LerayHopf ν a.val u G → ∀ δ, cutoff ν a.val < δ →
      NativeRestartTailsAt ν a.val u G δ

theorem edge_native_cover (tail : ∀ ν : ℝ, 0 < ν → SubcriticalH1Tails ν) :
    NativeCover3 := by
  intro ν hν a ha u G hu δ hδ
  exact nativeRestartTailsAt_of_subcriticalH1_tails hν ha hu hδ (tail ν hν)

/-- P08: matched periodic paths, retaining the exact same pair, probes
and original Euclidean gradient. Universal coverage is an open input. -/
def MatchedCover3 : Prop :=
  ∀ ν (hν : 0 < ν) (a : EnergyDatum), a.val ≠ 0 →
    ∀ u G, LerayHopf ν a.val u G → ∀ δ (hδ : cutoff ν a.val < δ),
      ∀ v H, LerayHopf ν (u δ) v H → Nonempty (MatchedTail hν hδ u G v)

/-- The P05/P06/P07 receiving edges already exist. One actual matched
record supplies smoothness, energy equality and equality to THIS rival.
No assertion of the existence of the record is made here. -/
theorem edge_matched_clauses {ν δ : ℝ} {a : SpatialL2}
    (hν : 0 < ν) (hδ : cutoff ν a < δ)
    {u : Velocity} {G : WeakGradient} {v : Velocity}
    (m : MatchedTail hν hδ u G v) :
    HasSmoothTail ν u δ ∧ TailEnergyEquality ν u G δ ∧
      SameVelocity (fun t => u (δ+t)) v := by
  obtain ⟨hs,he⟩ := m.limits.smooth_and_energy
  exact ⟨hs,he,sameVelocity_of_periodic_probe_limits hν hδ _ _
    m.pair m.probe m.original_limit m.future_limit⟩

def HybridCover3 : Prop :=
  ∀ ν (hν : 0 < ν) (a : EnergyDatum), a.val ≠ 0 →
    ∀ u G, LerayHopf ν a.val u G → ∀ δ (hδ : cutoff ν a.val < δ),
      (∀ v H, LerayHopf ν (u δ) v H →
        Nonempty (MatchedTail hν hδ u G v)) ∨
      NativeRestartTailsAt ν a.val u G δ

/-- A1: the OR belongs INSIDE the exact root's quantifiers. -/
theorem edge_hybrid_root (existsPath : WeakExistence3)
    (cover : HybridCover3) : PhysicalRoot.QuasiFeffermanA :=
  physicalQFA_of_periodic_or_native_tails existsPath cover

theorem edge_periodic_recovery (existsPath : WeakExistence3)
    (matched : MatchedCover3) : ∀ ν (hν : 0 < ν), PeriodicRecovery ν hν := by
  intro ν hν
  exact ⟨existsPath ν hν, matched ν hν⟩

theorem edge_periodic_root (existsPath : WeakExistence3)
    (matched : MatchedCover3) : PhysicalRoot.QuasiFeffermanA :=
  physicalQFA_of_periodic_recovery (edge_periodic_recovery existsPath matched)

/-- D02/D03: BOTH obstruction transfers, not the equivalence itself as
an unexplained extra axiom. -/
def PeriodicToWhole3 : Prop :=
  ∀ ν : ℝ, 0 < ν → NSEABReduction.PeriodicObstruction ν →
    NSEABReduction.WholeSpaceObstruction ν

def WholeToPeriodic3 : Prop :=
  ∀ ν : ℝ, 0 < ν → NSEABReduction.WholeSpaceObstruction ν →
    NSEABReduction.PeriodicObstruction ν

def Domains3 : Prop :=
  ∀ ν : ℝ, 0 < ν → (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν)

/-- D04: use the existing exact H0108 obstruction reduction. -/
theorem edge_domains (pw : PeriodicToWhole3) (wp : WholeToPeriodic3) :
    Domains3 := by
  intro ν hν
  exact (NSEABReduction.equivalence_iff_obstruction_transfer ν hν).mpr
    ⟨wp ν hν, pw ν hν⟩

/-- A2: preserve the exact QNSED case-dependent recovery interfaces. -/
def RegularRecovery3 : Prop :=
  ∀ ν (hν : 0 < ν), R3Ehrenfest.NSE_A ν →
    EhrenfestObstruction.NSE_B ν → PeriodicRecovery ν hν

def ObstructedRecovery3 : Prop :=
  ∀ ν (hν : 0 < ν), NSEABReduction.WholeSpaceObstruction ν →
    (∃ a : EhrenfestObstruction.SmoothDatum,
      XRegular.qfbBudget3 ν hν a = ⊤ ∧ XRegular.qfbTails3 ν a) →
    PeriodicRecovery ν hν

theorem edge_qnsed_root (pw : PeriodicToWhole3) (wp : WholeToPeriodic3)
    (regularCase : RegularRecovery3) (obstructedCase : ObstructedRecovery3) :
    PhysicalRoot.QuasiFeffermanA :=
  QNSED (edge_domains pw wp) regularCase obstructedCase

/-- A3: QFB is an existing source theorem; domain and physical tail
failure transfers remain distinct hypotheses. -/
theorem edge_transfer_root (pw : PeriodicToWhole3) (wp : WholeToPeriodic3)
    (transfer : ∀ ν : ℝ, 0 < ν → TailTransfer ν) :
    PhysicalRoot.QuasiFeffermanA :=
  physicalQFA_of_qfb_and_nseAB QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED
    (edge_domains pw wp) transfer

/-- Goal 2, native conditional closure. Every still-open construction
appears in one of the explicit bridge/edge premises. No final root,
SubcriticalH1Tails or global smooth NSE hypothesis is supplied. -/
theorem conditional_QFA3_native (g : TestGraphCalibration)
    (density : C01 g) (comparisonEdges : ComparisonEdges g)
    (continuationEdges : ContinuationEdges)
    (glue : SmoothGluing3) (localSmooth : LocalSmoothWindow3)
    (existsPath : WeakExistence3) :
    PhysicalRoot.QuasiFeffermanA := by
  have cmp : Comparison3 := edge_conditional_comparison g density comparisonEdges
  have cover := continuationEdges.restart cmp
  have kinetic := comparisonEdges.kinetic density (comparisonEdges.moving density)
  have ef := continuationEdges.energyFuture cover kinetic cmp
  have smooth := glue cover localSmooth
  exact edge_native_root existsPath ef smooth

/-- Goal 2, merged conditional closure. Native comparison and E/F can be
used together with a separately recovered per-path smooth tail. This
deliberately does not require the independent domain-equivalence lane. -/
theorem conditional_QFA3_merged (g : TestGraphCalibration)
    (density : C01 g) (comparisonEdges : ComparisonEdges g)
    (continuationEdges : ContinuationEdges)
    (smooth : SharpSmooth3) (existsPath : WeakExistence3) :
    PhysicalRoot.QuasiFeffermanA := by
  have cmp : Comparison3 := edge_conditional_comparison g density comparisonEdges
  have cover := continuationEdges.restart cmp
  have kinetic := comparisonEdges.kinetic density (comparisonEdges.moving density)
  have ef := continuationEdges.energyFuture cover kinetic cmp
  exact edge_clause_root existsPath (edge_energyFuture_at_cutoff ef) smooth

end
end AttackOnStokes.QFAEquivalence3.BottomUp
