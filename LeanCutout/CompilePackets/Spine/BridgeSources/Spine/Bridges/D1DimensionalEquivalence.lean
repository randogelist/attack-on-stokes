import ModifiedNSE.AllDimensions

/-! # NSE_AB_DIMENSIONAL_EXTENSION

Conditional dimensional lift of the H0108 / D1-TRANSFER architecture.
Use the actual native unforced NSE predicates and datum classes:
solenoidal Schwartz on Euclidean space and smooth solenoidal mean-zero
on the torus. The native per-datum analytic packages are explicit inputs.

The two missing physical transfers are stated at the level of individual
Fourier-obstruction witnesses, not as the desired A/B equivalence.
No identification of data spaces alone gives a nonlinear transfer.
No claim of unconditional global regularity is made.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.D1DimensionalEquivalence

open ModifiedNSE ModifiedNSE.AllDimensions
open scoped ENNReal

/-- Native families at one fixed dimension and viscosity. -/
structure Inputs (d : ℕ) (ν : ℝ) where
  whole : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a
  periodic : ∀ a : PeriodicDatum d, PeriodicInputs ν a

variable {d : ℕ} {ν : ℝ}

/-- The whole-space witness fails its own native Fourier window test. -/
def WholeObstruction (I : Inputs d ν) : Prop :=
  ∃ a : Euclidean.Datum d, ¬ Euclidean.FourierFinite (I.whole a).family

/-- The periodic witness fails its own native Fourier window test. -/
def PeriodicObstruction (I : Inputs d ν) : Prop :=
  ∃ a : PeriodicDatum d, ¬ Periodic.FourierFinite (I.periodic a).tower

/-- Two genuinely separate analytical witness-transfer obligations.
The approximating data need not be identical across the two domains.
A construction by solenoidal localization/periodization and uniform
continuation would have to prove these implications, not assume a
Fréchet-space isomorphism transports NSE evolution. -/
structure ObstructionTransfers (I : Inputs d ν) : Prop where
  wholeToPeriodic :
    ∀ a : Euclidean.Datum d,
      (¬ Euclidean.FourierFinite (I.whole a).family) →
      ∃ b : PeriodicDatum d, ¬ Periodic.FourierFinite (I.periodic b).tower
  periodicToWhole :
    ∀ b : PeriodicDatum d,
      (¬ Periodic.FourierFinite (I.periodic b).tower) →
      ∃ a : Euclidean.Datum d, ¬ Euclidean.FourierFinite (I.whole a).family

/-- E1: the native Euclidean obstruction characterization. -/
theorem not_nseA_iff (hν : 0 < ν) (I : Inputs d ν) :
    (¬ NSE_A d ν) ↔ WholeObstruction I := by
  classical
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hnone
    apply hn
    intro a
    apply (wholeSpace_datum hν (I.whole a)).mpr
    exact Classical.byContradiction (fun hf => hnone ⟨a, hf⟩)
  · rintro ⟨a, ha⟩ hA
    exact ha ((wholeSpace_datum hν (I.whole a)).mp (hA a))

/-- E2: the native periodic obstruction characterization. -/
theorem not_nseB_iff (hν : 0 < ν) (I : Inputs d ν) :
    (¬ NSE_B d ν) ↔ PeriodicObstruction I := by
  classical
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hnone
    apply hn
    intro a
    apply (periodic_datum hν (I.periodic a)).mpr
    exact Classical.byContradiction (fun hf => hnone ⟨a, hf⟩)
  · rintro ⟨a, ha⟩ hB
    exact ha ((periodic_datum hν (I.periodic a)).mp (hB a))

/-- E3: both physical directions are equivalent to the two witness transfers.
The obstruction directions reverse the regularity directions. -/
theorem nse_equivalence_iff_transfers (hν : 0 < ν) (I : Inputs d ν) :
    (NSE_A d ν ↔ NSE_B d ν) ↔ ObstructionTransfers I := by
  classical
  have hA := not_nseA_iff hν I
  have hB := not_nseB_iff hν I
  constructor
  · intro h
    constructor
    · intro a ha
      apply hB.mp
      intro regB
      exact (hA.mpr ⟨a, ha⟩) (h.mpr regB)
    · intro b hb
      apply hA.mp
      intro regA
      exact (hB.mpr ⟨b, hb⟩) (h.mp regA)
  · intro transfer
    constructor
    · intro regA
      apply Classical.byContradiction
      intro hnB
      obtain ⟨b, hb⟩ := hB.mp hnB
      exact (hA.mpr (transfer.periodicToWhole b hb)) regA
    · intro regB
      apply Classical.byContradiction
      intro hnA
      obtain ⟨a, ha⟩ := hA.mp hnA
      exact (hB.mpr (transfer.wholeToPeriodic a ha)) regB

/-- Conditional endpoint in every finite dimension >= 2 and at every
positive viscosity. The analytic input families and both transfers
remain explicit, dimension-indexed hypotheses. -/
theorem NSE_AB_DIMENSIONAL_EXTENSION
    (I : ∀ (d : ℕ) (ν : ℝ), 2 ≤ d → 0 < ν → Inputs d ν)
    (transfer : ∀ (d : ℕ) (ν : ℝ) (hd : 2 ≤ d) (hν : 0 < ν),
      ObstructionTransfers (I d ν hd hν)) :
    ∀ (d : ℕ) (ν : ℝ), 2 ≤ d → 0 < ν → (NSE_A d ν ↔ NSE_B d ν) := by
  intro d ν hd hν
  exact (nse_equivalence_iff_transfers hν (I d ν hd hν)).mpr
    (transfer d ν hd hν)

/-- Native viscosity-normalized peak on the whole-space window n+1. -/
noncomputable def wholePeak (I : Inputs d ν) (a : Euclidean.Datum d)
    (n : ℕ) : ℝ≥0∞ :=
  WindowComparison.normalizedPeak (Euclidean.cutoffCharge (I.whole a).family)
    ν ((n : ℝ) + 1)

/-- Native viscosity-normalized peak on the periodic window n+1. -/
noncomputable def periodicPeak (I : Inputs d ν) (b : PeriodicDatum d)
    (n : ℕ) : ℝ≥0∞ :=
  WindowComparison.normalizedPeak (Periodic.cutoffCharge (I.periodic b).tower)
    ν ((n : ℝ) + 1)

/-- A finite-error comparison on every target window suffices. The source
datum and source horizon can depend on the target datum and window.
Neither a uniform-in-horizon constant nor a common source datum is
required. Establishing these comparisons for actual domain approximations
is still an analytical obligation. -/
structure WindowComparisons (I : Inputs d ν) : Prop where
  wholeBound :
    ∀ (a : Euclidean.Datum d) (n : ℕ),
      ∃ (b : PeriodicDatum d) (m : ℕ) (C : ℝ≥0∞),
        C < ⊤ ∧ wholePeak I a n ≤ periodicPeak I b m + C
  periodicBound :
    ∀ (b : PeriodicDatum d) (n : ℕ),
      ∃ (a : Euclidean.Datum d) (m : ℕ) (C : ℝ≥0∞),
        C < ⊤ ∧ periodicPeak I b n ≤ wholePeak I a m + C

/-- W01: periodic regularity transfers to the whole space through its
native window bounds. -/
theorem nseA_of_periodic_window_bounds (hν : 0 < ν) (I : Inputs d ν)
    (bound : ∀ (a : Euclidean.Datum d) (n : ℕ),
      ∃ (b : PeriodicDatum d) (m : ℕ) (C : ℝ≥0∞),
        C < ⊤ ∧ wholePeak I a n ≤ periodicPeak I b m + C)
    (regB : NSE_B d ν) : NSE_A d ν := by
  intro a
  apply (wholeSpace_datum hν (I.whole a)).mpr
  change ∀ n : ℕ, wholePeak I a n < ⊤
  intro n
  obtain ⟨b, m, C, hC, hle⟩ := bound a n
  have hb : ∀ k : ℕ, periodicPeak I b k < ⊤ :=
    (periodic_datum hν (I.periodic b)).mp (regB b)
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hb m, hC⟩)

/-- W02: whole-space regularity transfers to the torus through its
native window bounds. -/
theorem nseB_of_whole_window_bounds (hν : 0 < ν) (I : Inputs d ν)
    (bound : ∀ (b : PeriodicDatum d) (n : ℕ),
      ∃ (a : Euclidean.Datum d) (m : ℕ) (C : ℝ≥0∞),
        C < ⊤ ∧ periodicPeak I b n ≤ wholePeak I a m + C)
    (regA : NSE_A d ν) : NSE_B d ν := by
  intro b
  apply (periodic_datum hν (I.periodic b)).mpr
  change ∀ n : ℕ, periodicPeak I b n < ⊤
  intro n
  obtain ⟨a, m, C, hC, hle⟩ := bound b n
  have ha : ∀ k : ℕ, wholePeak I a k < ⊤ :=
    (wholeSpace_datum hν (I.whole a)).mp (regA a)
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨ha m, hC⟩)

/-- W03: explicit finite-error window comparisons supply both of the
obstruction transfers in the registered conditional endpoint. -/
theorem obstructionTransfers_of_windowComparisons (hν : 0 < ν)
    (I : Inputs d ν) (W : WindowComparisons I) : ObstructionTransfers I :=
  (nse_equivalence_iff_transfers hν I).mp
    ⟨nseB_of_whole_window_bounds hν I W.periodicBound,
      nseA_of_periodic_window_bounds hν I W.wholeBound⟩

/-- Alternative all-dimensional closure using concrete native peak
comparisons as the only additional cross-domain hypotheses. -/
theorem NSE_AB_DIMENSIONAL_EXTENSION_OF_WINDOW_COMPARISONS
    (I : ∀ (d : ℕ) (ν : ℝ), 2 ≤ d → 0 < ν → Inputs d ν)
    (W : ∀ (d : ℕ) (ν : ℝ) (hd : 2 ≤ d) (hν : 0 < ν),
      WindowComparisons (I d ν hd hν)) :
    ∀ (d : ℕ) (ν : ℝ), 2 ≤ d → 0 < ν → (NSE_A d ν ↔ NSE_B d ν) :=
  NSE_AB_DIMENSIONAL_EXTENSION I
    (fun d ν hd hν =>
      obstructionTransfers_of_windowComparisons hν (I d ν hd hν) (W d ν hd hν))

#check @NSE_AB_DIMENSIONAL_EXTENSION
#check @NSE_AB_DIMENSIONAL_EXTENSION_OF_WINDOW_COMPARISONS

end AttackOnStokes.Bridges.D1DimensionalEquivalence
