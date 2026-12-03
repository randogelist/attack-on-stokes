import ModifiedNSE.AllDimensions
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Spine.Bridges.D2_EUCLID
import Spine.Bridges.D2_TORUS
import Spine.Bridges.DimensionalEnergyPath
import Spine.Bridges.CriticalContinuation

/-! The H0108, PR01, PO07 and H12Small rows use the same dimension and viscosity
on Euclidean space and the unit torus. Each row retains its native datum class. -/

namespace AttackOnStokes.Bridges.PriorityBaseDimensional

open MeasureTheory Set ModifiedNSE ModifiedNSE.AllDimensions
open FourierTrace StokesSpectrum SpectralInterpolation CriticalGraphBudget
open scoped ENNReal

noncomputable section

/-- On divergence-free Schwartz data and smooth mean-zero torus data, each failed
universal Fourier test has a datum witnessing failure on the other domain exactly
when the two physical regularity assertions are equivalent. -/
def ObstructionTransfer (d : ℕ) (ν : ℝ) : Prop :=
  ∀ (wp : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a)
    (pp : ∀ a : PeriodicDatum d, PeriodicInputs ν a),
    (NSE_A d ν ↔ NSE_B d ν) ↔
      ((∃ a, ¬Euclidean.FourierFinite (wp a).family) ↔
       (∃ a, ¬Periodic.FourierFinite (pp a).tower))

theorem obstructionTransfer (d : ℕ) {ν : ℝ} (hν : 0 < ν) : ObstructionTransfer d ν := by
  intro wp pp
  rw [← fourier_transfer_iff hν wp pp, ← not_forall, ← not_forall]
  exact ⟨Iff.not, fun h => by simpa only [Classical.not_not] using h.not⟩

/-- The first d primes give a concrete torus indexing in every dimension. -/
def coordinatePrimes (d : ℕ) : D2_TORUS.Primes d where
  p i := Nat.nth Nat.Prime i.val
  prime i := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val
  distinct := (Nat.nth_injective Nat.infinite_setOfPred_prime).comp Fin.val_injective

/-- The torus transform is available for any choice of distinct primes.
The Euclidean transform uses Lebesgue frequencies and all Sobolev orders. -/
def FourierCoordinates (d : ℕ) (ν : ℝ) : Prop :=
  ∀ (i : Fin d), D2_EUCLID.conclusion (D2_EUCLID.nativeContext i) ∧
    ∀ (P : D2_TORUS.Primes d) (t : ℝ),
      letI : TopologicalSpace (D2_TORUS.physicalSpace d) := D2_TORUS.physicalTopology d
      letI : TopologicalSpace (D2_TORUS.constrainedSpace P) := D2_TORUS.primeTopology P
      D2_TORUS.conclusion (D2_TORUS.physicalContext P ν t i)

theorem fourierCoordinates (d : ℕ) (ν : ℝ) : FourierCoordinates d ν :=
  fun i => ⟨D2_EUCLID.nativeConclusion i, fun P t => D2_TORUS.nativeConclusion P ν t i⟩

section EnergyPaths

open D3_QFB D3_QFB.EnergyPath Filter
open scoped Topology

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] (S : Space d Ω)

/-- All restart assertions concern the trace and gradient of the original path. -/
def PhysicalRestart {ν : ℝ} {a : Field S} {U : ℝ → Field S} (w : Witness S ν a U) (t : ℝ) : Prop :=
  smoothTail S ν U t ∧
  (∀ s, t ≤ s → ‖U s‖ ^ 2 + 2 * ν * (∫ r in Icc t s, dissip S w.grad r) = ‖U t‖ ^ 2) ∧
  Nonempty (Witness S ν (U t) (fun s => U (s + t))) ∧
  ∀ V : ℝ → Field S, Nonempty (Witness S ν (U t) V) → ∀ s, 0 ≤ s → V s = U (s + t)

/-- The selected trace is strong from the right and its original gradient
spends vanishing energy on intervals shrinking to that trace. -/
def StrongStart {ν : ℝ} {a : Field S} {U : ℝ → Field S} (w : Witness S ν a U) (r : ℝ) : Prop :=
  good S w r ∧ Tendsto U (𝓝[≥] r) (𝓝 (U r)) ∧
  Tendsto (fun s => ∫ z in Icc r s, dissip S w.grad z) (𝓝[≥] r) (𝓝 0)

/-- Every physical energy path has a strong right trace with dissipation
density below κ before the same explicit waiting time for its datum. -/
theorem lowDissipationStart {ν κ : ℝ} (hν : 0 < ν) (hκ : 0 < κ)
    {a : Field S} {U : ℝ → Field S} (w : Witness S ν a U)
    {t : ℝ} (ht : ‖a‖ ^ 2 / (2 * ν * κ) < t) :
    ∃ r ∈ Ioo 0 t, StrongStart S w r ∧ dissip S w.grad r < κ := by
  have ht0 : 0 < t := (div_nonneg (sq_nonneg _) (by positivity)).trans_lt ht
  have incl : Ioo (0 : ℝ) t ⊆ Ici 0 := fun _ h => h.1.le
  have closedIncl : Ioo (0 : ℝ) t ⊆ Icc 0 t := fun _ h => ⟨h.1.le, h.2.le⟩
  have nonneg (r : ℝ) : 0 ≤ dissip S w.grad r :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound : (∫ r in Ioo 0 t, dissip S w.grad r) ≤ ∫ r in Icc 0 t, dissip S w.grad r :=
    setIntegral_mono_set (w.finiteDissipation t ht0.le) (.of_forall nonneg)
      (.of_forall fun _ h => @closedIncl _ h)
  have energy := w.energy t ht0.le
  have strict := (div_lt_iff₀ (by positivity : 0 < 2 * ν * κ)).mp ht
  have cost : (∫ r in Ioo 0 t, dissip S w.grad r) < t * κ := by
    apply lt_of_mul_lt_mul_left (a := 2 * ν) _ (by positivity)
    have cap := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2 * ν by positivity)
    nlinarith only [cap, energy, sq_nonneg ‖U t‖, strict]
  obtain ⟨r, hr, hg, low⟩ := Admission.good_time ht0 _ (good S w)
    ((w.finiteDissipation t ht0.le).mono_set closedIncl)
    ((w.gradient.and w.laterEnergy).filter_mono (ae_mono (Measure.restrict_mono incl le_rfl))) cost
  exact ⟨r, hr, ⟨hg, good_right_trace S hν hr.1.le hg⟩, low⟩

/-- The zero datum has an actual global path and all its restarts are regular.
For arbitrary data the displayed small-gradient continuation suffices. -/
def EnergyTails (ν : ℝ) : Prop :=
  (Nonempty (Witness S ν 0 (fun _ => 0)) ∧ ∀ (U : ℝ → Field S) (w : Witness S ν 0 U),
    ∀ t, 0 ≤ t → PhysicalRestart S w t) ∧
  (∀ (κ : ℝ), 0 < κ → ∀ (a : Field S) (U : ℝ → Field S) (w : Witness S ν a U),
    ∀ t, ‖a‖ ^ 2 / (2 * ν * κ) < t →
    (∃ r ∈ Ioo 0 t, StrongStart S w r ∧ dissip S w.grad r < κ) ∧
    ((∀ r ∈ Ioo 0 t, StrongStart S w r → dissip S w.grad r < κ → PhysicalRestart S w t) →
      PhysicalRestart S w t)) ∧
  ∀ (ε : ℝ), 0 < ε → ∀ (a : Field S) (U : ℝ → Field S) (w : Witness S ν a U),
    ∀ t, ‖a‖ ^ 4 / (4 * ε ^ 4 * ν ^ 5) < t →
    ∃ r ∈ Ioo 0 t, StrongStart S w r ∧ ‖U r‖ ^ 2 * dissip S w.grad r < (ε * ν) ^ 4

theorem energyTails {ν : ℝ} (hν : 0 < ν) : EnergyTails S ν := by
  obtain ⟨existsZero, uniqueZero⟩ := zero_tail S hν
  refine ⟨⟨existsZero, ?_⟩, ?_, ?_⟩
  · intro U w t ht
    exact ⟨zero_smooth S hν w ht, (uniqueZero U w).2 t ht⟩
  · intro κ hκ a U w t ht
    have low := lowDissipationStart S hν hκ w ht
    refine ⟨low, ?_⟩
    obtain ⟨r, hr, good, small⟩ := low
    exact fun restart => restart r hr good small
  · intro ε hε a U w t ht
    obtain ⟨r, hr, hg, small⟩ := energyProductStart S hν hε w ht
    exact ⟨r, hr, ⟨hg, good_right_trace S hν hr.1.le hg⟩, small⟩

end EnergyPaths

open CriticalMetric CriticalDomainBudget

/-- Strict smallness gives kinetic balance, critical dissipation and quartic
control on every closed interval supporting the indicated local graph solution. -/
def CriticalBounds (q : ℕ) (ν : ℝ) : Prop :=
  (∀ (T : ℝ) (hT : 0 < T) (x : slab (CriticalEuclidean.M q) T),
    localEquation (CriticalEuclidean.M q) true x (SpatialFlux.Euclidean.B q) (ν := ν) →
    euclideanD q * μ (CriticalEuclidean.M q) (physical (CriticalEuclidean.M q) true) q x < ν →
    Estimates (CriticalEuclidean.M q) q true (euclideanD q) hT x (ν := ν)) ∧
  ∀ (hom : Bool) (T : ℝ) (hT : 0 < T) (x : slab (CriticalPeriodic.M q hom) T),
    localEquation (CriticalPeriodic.M q hom) (!hom) x (SpatialFlux.Periodic.B q hom) (ν := ν) →
    periodicD q * μ (CriticalPeriodic.M q hom) (physical (CriticalPeriodic.M q hom) (!hom)) q x < ν →
    Estimates (CriticalPeriodic.M q hom) q (!hom) (periodicD q) hT x (ν := ν)

theorem criticalBounds (q : ℕ) (ν : ℝ) : CriticalBounds q ν :=
  ⟨fun _ hT x => CriticalDomainBudget.euclidean q hT x,
   fun hom _ hT x => CriticalDomainBudget.periodic q hom hT x⟩

open CriticalEndpoint

/-- Under the same strict margin, compatible critical graph prefixes on either
domain extend the original trace past every positive finite cap. -/
def CriticalExtension (q : ℕ) {ν : ℝ} (hν : 0 < ν) : Prop :=
  (∀ T, 0 < T → ∀ (a : H (CriticalEuclidean.M q)) (u v : ℝ → H (CriticalEuclidean.M q)),
    euclideanD q * ‖Q (physical _ true) q a‖ < ν →
    prefixes _ true (-(SpatialFlux.Euclidean.B q)) hν T a u v →
    Longer _ true (-(SpatialFlux.Euclidean.B q)) T ν hν a u) ∧
  ∀ T, 0 < T → ∀ (a : H (CriticalPeriodic.M q false)) (u v : ℝ → H (CriticalPeriodic.M q false)),
    periodicD q * ‖Q (physical _ true) q a‖ < ν →
    prefixes _ true (-(SpatialFlux.Periodic.B q false)) hν T a u v →
    Longer _ true (-(SpatialFlux.Periodic.B q false)) T ν hν a u

theorem criticalExtension (q : ℕ) {ν : ℝ} (hν : 0 < ν) : CriticalExtension q hν :=
  ⟨fun _ hT => CriticalContinuation.euclidean q hT hν,
   fun _ hT => CriticalContinuation.periodic q hT hν⟩

/-- A common physical dimension d = q + 2 and viscosity for all four rows. -/
structure FirstFour (q : ℕ) (ν : ℝ) : Prop where
  h0108 : ObstructionTransfer (q + 2) ν
  pr01 : FourierCoordinates (q + 2) ν
  po07Euclidean : EnergyTails (D3_QFB.EnergyPath.euclidean (q + 2)) ν
  po07Periodic : EnergyTails (D3_QFB.EnergyPath.periodic (q + 2)) ν
  h12Small : CriticalBounds q ν
  h12Continuation : ∀ hν : 0 < ν, CriticalExtension q hν

theorem firstFour (q : ℕ) {ν : ℝ} (hν : 0 < ν) : FirstFour q ν :=
  ⟨obstructionTransfer _ hν, fourierCoordinates _ _, energyTails _ hν, energyTails _ hν,
   criticalBounds q ν, criticalExtension q⟩

#print axioms firstFour

end
end AttackOnStokes.Bridges.PriorityBaseDimensional
