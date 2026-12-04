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

#check @NSE_AB_DIMENSIONAL_EXTENSION

end AttackOnStokes.Bridges.D1DimensionalEquivalence
