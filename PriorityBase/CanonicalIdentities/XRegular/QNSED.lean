import XRegular.QFACalibratedContinuation
import XRegular.QFAFiniteTimeTests
import XRegular.QFASpectralSmoothing
import XRegular.QFATestGraphDensity
import XRegular.QFATransportLimit
import XRegular.QFAFromQFB
import XRegular.QFAFiniteHorizon
import XRegular.QFAEnergyApproximation
import XRegular.QNSEDCompactness
import XRegular.QNSEDRestartClosure

/-! Assembly of the physical R³ QFA statement from a whole-space existence
theorem and limits of matched periodic paths. The compactness and recovery
assumptions are stated on the original paths and their original gradients. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set MethbokeAddon QuasiFeffermanA QuasiFeffermanA.PhysicalRoot
open scoped ContDiff Interval Topology

namespace PeriodicRestartPair

variable {ν δ : ℝ} {a : SpatialL2} (p : PeriodicRestartPair ν a δ)

/-- The classical representatives below are selected by PO07 from the supplied
periodic path at the specified time. -/
private theorem hasTail (hν : 0 < ν) (hδ : cutoff ν a < δ) :
    QuasiFeffermanB.HasSmoothTail ν p.original (δ / p.clock) :=
  (periodic_tail_at_qfa_start hν p.clock_pos a p.datum p.solenoidal p.cutoff_bound
    p.original_lh hδ).1

noncomputable def smoothVelocity (hν : 0 < ν) (hδ : cutoff ν a < δ) :
    SingularClosure.Velocity := (p.hasTail hν hδ).choose

noncomputable def smoothPressure (hν : 0 < ν) (hδ : cutoff ν a < δ) :
    SingularClosure.Pressure := (p.hasTail hν hδ).choose_spec.choose

theorem classicalTail (hν : 0 < ν) (hδ : cutoff ν a < δ) :
    QuasiFeffermanB.ClassicalTail ν (δ / p.clock)
      (p.smoothVelocity hν hδ) (p.smoothPressure hν hδ) :=
  (p.hasTail hν hδ).choose_spec.choose_spec.1

/-- Kinetic energy in a cell with side √clock after Navier–Stokes scaling. -/
noncomputable def cellEnergy (t : ℝ) : ℝ :=
  Real.sqrt p.clock * SingularClosure.physicalEnergy (p.original (t / p.clock))

/-- Accumulated dissipation on the same cell in the same time units. -/
noncomputable def cellDissipation (t : ℝ) : ℝ :=
  Real.sqrt p.clock * ∫ s in δ / p.clock..t / p.clock,
    SingularClosure.criticalGradientEnergy (p.gradient s)

theorem cell_energy_identity (hν : 0 < ν) (hδ : cutoff ν a < δ) {t : ℝ} (ht : δ ≤ t) :
    p.cellEnergy t + 2 * ν * p.cellDissipation t = p.cellEnergy δ := by
  have he := (periodic_tail_at_qfa_start hν p.clock_pos a p.datum p.solenoidal
    p.cutoff_bound p.original_lh hδ).2.1 _ (div_le_div_of_nonneg_right ht p.clock_pos.le)
  unfold cellEnergy cellDissipation
  linear_combination Real.sqrt p.clock * he

/-- The uniform cutoff comparison in this construction is incompatible with
recovering the full nonzero datum's initial kinetic energy by ordinary cell
scaling. This does not impose an initial-energy limit on tail comparisons. -/
theorem not_tendsto_initial_cell_energy (ha : a ≠ 0) (pair : ℕ → PeriodicRestartPair ν a δ) :
    ¬ Tendsto (fun n => Real.sqrt (pair n).clock * ‖(pair n).datum‖ ^ 2)
      atTop (𝓝 (‖a‖ ^ 2)) := by
  intro hi
  have hlim := (hi.pow 2).const_mul (27 * Real.pi ^ 2)
  have bound (n : ℕ) :
      27 * Real.pi ^ 2 * (Real.sqrt (pair n).clock * ‖(pair n).datum‖ ^ 2)^2 ≤
        64 * ‖a‖ ^ 4 := by
    rw [mul_pow, Real.sq_sqrt (pair n).clock_pos.le, ← pow_mul]
    simpa only [Nat.reduceMul, mul_assoc] using (pair n).cutoff_bound
  have hb := le_of_tendsto_of_tendsto' hlim tendsto_const_nhds bound
  have hπ : 64 < 27 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have he := mul_lt_mul_of_pos_right hπ (pow_pos (norm_pos_iff.mpr ha) 4)
  nlinarith

end PeriodicRestartPair

/-- Scaled divergence and momentum terms of a classical solution on the unit
torus, evaluated on the cell with side √c in physical coordinates. -/
noncomputable def scaledDiv (c : ℝ) (v : SingularClosure.Velocity) (t : ℝ) (x : Space) :=
  c⁻¹ * SingularClosure.divergence (v (t/c)) ((Real.sqrt c)⁻¹ • x)

noncomputable def scaledAcceleration (c : ℝ) (v : SingularClosure.Velocity)
    (p : SingularClosure.Pressure) (t : ℝ) (x : Space) :=
  let y := (Real.sqrt c)⁻¹ • x
  (c * Real.sqrt c)⁻¹ • (SingularClosure.timeDerivative v (t/c) y +
    SingularClosure.convection (v (t/c)) y + SingularClosure.gradient (p (t/c)) y)

noncomputable def scaledLaplacian (c : ℝ) (v : SingularClosure.Velocity)
    (t : ℝ) (x : Space) :=
  (c * Real.sqrt c)⁻¹ • SingularClosure.laplacian (v (t/c)) ((Real.sqrt c)⁻¹ • x)

/-- A smooth limit representative and pressure, the differential limits needed
in the equation, and the kinetic and dissipation limits for the original path.
No equation, energy equality or uniqueness of the Euclidean tail is assumed. -/
structure TailLimits {ν δ : ℝ} {a : SpatialL2} (hν : 0 < ν) (hδ : cutoff ν a < δ)
    (u : Velocity) (G : WeakGradient) (pair : ℕ → PeriodicRestartPair ν a δ) where
  velocity : SingularClosure.Velocity
  pressure : SingularClosure.Pressure
  velocity_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Space => velocity z.1 z.2) (tailSpacetime δ)
  pressure_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Space => pressure z.1 z.2) (tailSpacetime δ)
  pressure_gauge : ∀ t ≥ δ, pressure t 0 = 0
  represents : ∀ t ≥ δ, (u t : Space → Space) =ᵐ[volume] velocity t
  divergence_limit : ∀ t ≥ δ, ∀ x, Tendsto (fun n =>
    scaledDiv (pair n).clock ((pair n).smoothVelocity hν hδ) t x) atTop
    (𝓝 (SingularClosure.divergence (velocity t) x))
  acceleration_limit : ∀ t ≥ δ, ∀ x, Tendsto (fun n =>
    scaledAcceleration (pair n).clock ((pair n).smoothVelocity hν hδ)
      ((pair n).smoothPressure hν hδ) t x) atTop
    (𝓝 (SingularClosure.timeDerivative velocity t x + SingularClosure.convection (velocity t) x +
      SingularClosure.gradient (pressure t) x))
  laplacian_limit : ∀ t ≥ δ, ∀ x, Tendsto (fun n =>
    scaledLaplacian (pair n).clock ((pair n).smoothVelocity hν hδ) t x) atTop
    (𝓝 (SingularClosure.laplacian (velocity t) x))
  energy_drop_limit : ∀ t ≥ δ, Tendsto
    (fun n => (pair n).cellEnergy δ - (pair n).cellEnergy t) atTop (𝓝 (‖u δ‖^2 - ‖u t‖^2))
  dissipation_limit : ∀ t ≥ δ, Tendsto (fun n => (pair n).cellDissipation t) atTop
    (𝓝 (∫ s in δ..t, ∑ j : Fin 3, ‖G s j‖^2))

theorem TailLimits.smooth_and_energy {ν δ : ℝ} {a : SpatialL2} {hν : 0 < ν}
    {hδ : cutoff ν a < δ} {u : Velocity} {G : WeakGradient}
    {pair : ℕ → PeriodicRestartPair ν a δ} (lim : TailLimits hν hδ u G pair) :
    HasSmoothTail ν u δ ∧ TailEnergyEquality ν u G δ := by
  constructor
  · refine ⟨lim.velocity, lim.pressure,
      ⟨lim.velocity_smooth, lim.pressure_smooth, ?_, ?_, lim.pressure_gauge⟩, lim.represents⟩
    · intro t ht x
      apply tendsto_nhds_unique (lim.divergence_limit t ht x)
      convert (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ))) using 1
      funext n
      simp only [scaledDiv, ((pair n).classicalTail hν hδ).divergence_free _
        (div_le_div_of_nonneg_right ht (pair n).clock_pos.le), mul_zero]
    · intro t ht x
      apply tendsto_nhds_unique (lim.acceleration_limit t ht x)
      have h := (lim.laplacian_limit t ht x).const_smul ν
      convert h using 1
      funext n
      dsimp only [scaledAcceleration, scaledLaplacian]
      rw [((pair n).classicalTail hν hδ).equation _
        (div_le_div_of_nonneg_right ht (pair n).clock_pos.le), smul_comm]
  · intro t ht
    have eqn (n : ℕ) : (pair n).cellEnergy δ - (pair n).cellEnergy t =
        2 * ν * (pair n).cellDissipation t := by
      linarith only [(pair n).cell_energy_identity hν hδ ht]
    have h := lim.energy_drop_limit t ht
    simp only [eqn] at h
    have := tendsto_nhds_unique h ((lim.dissipation_limit t ht).const_mul (2*ν))
    linarith

/-- One comparison for a supplied Euclidean path and a rival future from its
own restart trace. Both probe sequences use the same maps on the same tori. -/
structure MatchedTail {ν δ : ℝ} {a : SpatialL2} (hν : 0 < ν) (hδ : cutoff ν a < δ)
    (u : Velocity) (G : WeakGradient) (v : Velocity) where
  pair : ℕ → PeriodicRestartPair ν a δ
  limits : TailLimits hν hδ u G pair
  probe : ℕ → SpatialL2 → SingularClosure.CriticalPhysicalL2 →L[ℝ] ℝ
  original_limit : ∀ t ≥ 0, ∀ φ : SpatialL2, Tendsto (fun n => probe n φ
    (SingularClosure.criticalL2Representative ((pair n).original ((δ+t)/(pair n).clock))))
    atTop (𝓝 (inner ℝ (u (δ+t)) φ))
  future_limit : ∀ t ≥ 0, ∀ φ : SpatialL2, Tendsto (fun n => probe n φ
    (SingularClosure.criticalL2Representative ((pair n).future (t/(pair n).clock))))
    atTop (𝓝 (inner ℝ (v t) φ))

/-- The outstanding analytic inputs at a fixed viscosity. -/
structure PeriodicRecovery (ν : ℝ) (hν : 0 < ν) : Prop where
  existsPath : ∀ a : EnergyDatum, a.val ≠ 0 → ∃ u G, LerayHopf ν a.val u G
  recover : ∀ a : EnergyDatum, a.val ≠ 0 →
    ∀ u G, LerayHopf ν a.val u G → ∀ δ (hδ : cutoff ν a.val < δ),
    ∀ v H, LerayHopf ν (u δ) v H → Nonempty (MatchedTail hν hδ u G v)

/-- A calibrated restart of this path before the physical cutoff, with
continuation and comparison for its H¹ datum at the requested elapsed time. -/
def NativeRestartTailsAt (ν : ℝ) (a : SpatialL2) (u : Velocity) (G : WeakGradient) (δ : ℝ) : Prop :=
  ∃ r : SafeH1Restart restartParameter ν a u G, r.time < cutoff ν a ∧
    let v := fun t => u (t + r.time)
    let H := fun t => G (t + r.time)
    HasSmoothTail ν v (δ - r.time) ∧ TailEnergyEquality ν v H (δ - r.time) ∧
      UniqueFuture ν v H (δ - r.time)

/-- The native subcritical theorem supplies the local alternative on the
exact restart selected from each original Euclidean path. -/
theorem nativeRestartTailsAt_of_subcriticalH1_tails {ν δ : ℝ} (hν : 0 < ν)
    {a : SpatialL2} (ha : a ≠ 0) {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν a u G) (hδ : cutoff ν a < δ) (tail : SubcriticalH1Tails ν) :
    NativeRestartTailsAt ν a u G δ := by
  obtain ⟨r, hr⟩ := restart_before_physical_cutoff hν ha hu
  have hshift := r.shifted_leray_hopf
  rw [← r.datum_velocity] at hshift
  exact ⟨r, hr, tail r.datum r.datum_small_product _ _ hshift (δ - r.time)
    (sub_pos.mpr (hr.trans hδ))⟩

/-- At each strict tail start of each original path, either matched periodic
limits or native continuation from its calibrated H¹ restart suffice for
the sharp physical QFA statement. Both routes use the original gradient. -/
theorem physicalQFA_of_periodic_or_native_tails
    (existsPath : ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum, a.val ≠ 0 →
      ∃ u G, LerayHopf ν a.val u G)
    (cover : ∀ ν (hν : 0 < ν) (a : EnergyDatum), a.val ≠ 0 →
      ∀ u G, LerayHopf ν a.val u G → ∀ δ (hδ : cutoff ν a.val < δ),
        (∀ v H, LerayHopf ν (u δ) v H → Nonempty (MatchedTail hν hδ u G v)) ∨
          NativeRestartTailsAt ν a.val u G δ) : PhysicalRoot.QuasiFeffermanA := by
  apply physicalQFA_iff_nonzero_tails.mpr
  intro ν hν a ha
  refine ⟨existsPath ν hν a ha, ?_⟩
  intro u G hu δ hδ
  rcases cover ν hν a ha u G hu δ hδ with matched | ⟨r, hr, native⟩
  · have hδ₀ : 0 ≤ δ := le_trans (by unfold cutoff; positivity) hδ.le
    let b : EnergyDatum := ⟨u δ, hu.solenoidal δ hδ₀⟩
    have hb : ∃ v H, LerayHopf ν b.val v H := by
      by_cases hz : b.val = 0
      · rw [hz]
        exact (ZeroDatum.datumConclusion_zero ν hν).1
      exact existsPath ν hν b hz
    obtain ⟨w, J, hw⟩ := hb
    obtain ⟨m⟩ := matched w J hw
    obtain ⟨hs, he⟩ := m.limits.smooth_and_energy
    refine ⟨hs, he, ?_⟩
    intro v H hv
    obtain ⟨p⟩ := matched v H hv
    exact sameVelocity_of_periodic_probe_limits hν hδ _ _ p.pair p.probe p.original_limit p.future_limit
  · obtain ⟨hs, he, hf⟩ := native
    obtain ⟨hs', he', hf'⟩ := tails_of_elapsed_time r.time_pos.le (hr.trans hδ) hs he hf
    exact ⟨hs', he', hf'.2⟩

/-- PO07 transfers the equation, energy equality and future uniqueness under
the indicated limits. The zero-datum case uses the native whole-space theorem. -/
theorem physicalQFA_of_periodic_recovery (input : ∀ ν hν, PeriodicRecovery ν hν) :
    PhysicalRoot.QuasiFeffermanA :=
  physicalQFA_of_periodic_or_native_tails (fun ν hν => (input ν hν).existsPath)
    (fun ν hν a ha u G hu δ hδ => Or.inl ((input ν hν).recover a ha u G hu δ hδ))

/-- QNSED joins the literal A/B equivalence to the QFB tail assembly at
each positive viscosity. The equivalence permits two cases: both smooth
solvability statements hold, or both domains carry obstructions. In the
latter case PO07 still supplies tails for the periodic witness. Constructing
the recovery data in these cases is a separate analytic obligation. -/
theorem QNSED
    (domains : ∀ ν : ℝ, 0 < ν → (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν))
    (regularCase : ∀ ν hν, R3Ehrenfest.NSE_A ν → EhrenfestObstruction.NSE_B ν →
      PeriodicRecovery ν hν)
    (obstructedCase : ∀ ν hν, NSEABReduction.WholeSpaceObstruction ν →
      (∃ a : EhrenfestObstruction.SmoothDatum,
        XRegular.qfbBudget3 ν hν a = ⊤ ∧ XRegular.qfbTails3 ν a) → PeriodicRecovery ν hν) :
    PhysicalRoot.QuasiFeffermanA := by
  apply physicalQFA_of_periodic_recovery
  intro ν hν
  have hab := domains ν hν
  by_cases hA : R3Ehrenfest.NSE_A ν
  · exact regularCase ν hν hA (hab.mp hA)
  · have ob := (NSEABReduction.not_NSE_A_iff_obstruction ν).mp hA
    exact obstructedCase ν hν ob (((XRegular.nseAB_iff_transfer_with_qfb_tails ν hν).mp hab).mp ob)

end AttackOnStokes.QFAEquivalence3
