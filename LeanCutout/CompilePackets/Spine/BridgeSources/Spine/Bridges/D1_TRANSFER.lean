import Spine.Bridges.Prelude

/-! # D1-TRANSFER · NSE_AB_DIMENSIONAL_EXTENSION

Scope. Use the actual native datum, regularity, maximal-front and obstruction contracts on each
domain. The arbitrary-dimensional import takes WholeSpaceInputs for every whole-space datum and
PeriodicInputs for every periodic datum. Its Euclidean datum is divergence-free Schwartz. A
statement on the larger H∞ core needs its own domain argument.

Registered identity. (A₃↔B₃)↔(O_R↔O_T); under wp,pp at the same d,ν, (F_R↔F_T)↔(A_d↔B_d).

Proof status in the dossier. Open beyond the deductions below. Both transfer directions remain
open in general. The local reduction neither transports data/trajectories nor constructs a
counterexample; extending the Euclidean universal test from Schwartz to H∞ would need its own
argument.

Dossier: endpoints/subspines/D1-TRANSFER.md
-/

namespace AttackOnStokes.Bridges.D1_TRANSFER

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context where
  whole : Prop
  periodic : Prop
  obstructionR : Prop
  obstructionT : Prop
  fourierR : Prop
  fourierT : Prop
  wholePackage : Prop
  periodicPackage : Prop
  wholeThree : Prop
  periodicThree : Prop

variable (ctx : Context)

/-- In three dimensions the A/B equivalence is exactly an equivalence of two obstruction
propositions. Inputs: equivalence_iff_obstruction_transfer, finite_front_exceeds_every_H1_bound,
finite_front_fails_endpoint_budget. -/
def step1 : Prop :=
  (ctx.wholeThree ↔ ctx.periodicThree) ↔ (ctx.obstructionR ↔ ctx.obstructionT)

/-- In arbitrary fixed d the supplied whole-space and periodic analytic packages give two separate
universal Fourier tests. Inputs: Datum, modified_nse_dimension. -/
def step2 : Prop :=
  ctx.wholePackage → ctx.periodicPackage → (ctx.whole ↔ ctx.fourierR) ∧ (ctx.periodic ↔
    ctx.fourierT)

/-- The two possible directions are independently necessary. Inputs: S1, S2,
equivalence_iff_obstruction_transfer, fourier_transfer_iff. -/
def step3 : Prop :=
  ctx.wholePackage → ctx.periodicPackage → ((ctx.fourierR → ctx.fourierT) ↔ (ctx.whole →
    ctx.periodic)) ∧ ((ctx.fourierT → ctx.fourierR) ↔ (ctx.periodic → ctx.whole))

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ (ctx.wholePackage → ctx.periodicPackage → ((ctx.fourierR ↔ ctx.fourierT) ↔ (ctx.whole
    ↔ ctx.periodic)))

/-- Stronger target awaiting the additional input or construction specified in the dossier. -/
def fullTarget : Prop :=
  (ctx.whole → ctx.periodic) ∧ (ctx.periodic → ctx.whole)

/-- The two physical implications require the same pair of domain packages. -/
theorem fullTarget_of_fourier_directions (identifications : step2 ctx)
    (whole : ctx.wholePackage) (periodic : ctx.periodicPackage)
    (toTorus : ctx.fourierR → ctx.fourierT) (toEuclid : ctx.fourierT → ctx.fourierR) :
    fullTarget ctx := by
  obtain ⟨r, t⟩ := identifications whole periodic
  exact ⟨fun h => t.mpr (toTorus (r.mp h)), fun h => r.mpr (toEuclid (t.mp h))⟩

end

end AttackOnStokes.Bridges.D1_TRANSFER
