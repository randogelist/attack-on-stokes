import Spine.Bridges.M11_1
import Spine.Bridges.M10_4

/-! # M11.3 · PC_GGH_STRUCTURAL_UNIT_GATE

Scope. Fix separately the positive FK finite-volume sums of M11.1 and either the realized forced
mass of M10.4 or the positive-radius closed budget of M10.6.

Registered identity. g_FK=(R+1)C_R/Z_R=1 at the finite root. g_tail=Tr Πₛ=1 at divergent action.
The cutoff certificate instead asserts 0≤D/r²≤1.

Proof status in the dossier. Derived on the registered inputs. The shared scalar value supplies
precisely the optional structural comparison. No common critical parameter, FK–PDE implication
or prime-indexed correspondence has been established.

Dossier: endpoints/subspines/M11.3.md
-/

namespace AttackOnStokes.Bridges.M11_3

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context where
  radius : ℕ
  connection : ℝ
  partition : ℝ
  terminalTrace : ℝ
  budget : ℝ
  cutoffRadius : ℝ
  divergent : Prop
  closedBudget : Prop

variable (ctx : Context)

/-- The FK root is a balance of two explicit nonnegative quantities. Inputs:
wiredMagnetization_root_iff. -/
def step1 : Prop :=
  0 ≤ ctx.connection → 0 < ctx.partition → ((ctx.radius : ℝ) + 1) * ctx.connection = ctx.partition →
    (ctx.radius : ℝ) * ctx.connection = ctx.partition - ctx.connection ∧ ((ctx.radius : ℝ) + 1) *
    ctx.connection / ctx.partition = 1

/-- The forced terminal law supplies an independently normalized scalar value. Inputs:
transform_zero. -/
def step2 : Prop :=
  (ctx.divergent → ctx.terminalTrace = 1) ∧ (ctx.closedBudget → ctx.budget / ctx.cutoffRadius ^ 2 ∈
    Set.Icc (0 : ℝ) 1)

/-- Only the equality certificate is transported by the comparison. Inputs: S1, S2. -/
def step3 : Prop :=
  0 < ctx.partition → ((ctx.radius : ℝ) + 1) * ctx.connection = ctx.partition → ctx.divergent →
    ctx.terminalTrace = 1 → ((ctx.radius : ℝ) + 1) * ctx.connection / ctx.partition =
    ctx.terminalTrace

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (0 < ctx.partition → ((ctx.radius : ℝ) + 1) * ctx.connection = ctx.partition → ((ctx.radius : ℝ) +
    1) * ctx.connection / ctx.partition = 1) ∧ (ctx.divergent → ctx.terminalTrace = 1) ∧
    (ctx.closedBudget → ctx.budget / ctx.cutoffRadius ^ 2 ∈ Set.Icc (0 : ℝ) 1)

end

end AttackOnStokes.Bridges.M11_3

namespace AttackOnStokes.Bridges.M11_3

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Evaluate the finite-volume FK sums at their own parameter. The trace and
the optional closed-radius budget come from their independently supplied data. -/
noncomputable def balanceContext (fk : M11_1.Context) (p : ℝ) (clock : M10_4.Context H)
    (budget radius : ℝ) : Context where
  radius := fk.radius
  connection := fk.connection p
  partition := fk.partition p
  terminalTrace := clock.trace (clock.operatorMass (Set.Ico clock.start clock.terminal))
  budget := budget
  cutoffRadius := radius
  divergent := clock.terminalAction = ⊤
  closedBudget := budget ≤ radius ^ 2

/-- At each finite FK root the clock trace shares its normalized value if
the independently restarted action diverges. A closed budget may attain one. -/
theorem separateUnitBalances (fk : M11_1.Context) (p : ℝ) (clock : M10_4.Context H)
    (terminalLaw : M10_4.step3 clock) {budget radius : ℝ} (hb : 0 ≤ budget) (hr : 0 < radius) :
    let c := balanceContext fk p clock budget radius
    conclusion c ∧ step1 c ∧ step2 c ∧ step3 c := by
  let c := balanceContext fk p clock budget radius
  have root (hz : 0 < c.partition) (h : ((c.radius : ℝ) + 1) * c.connection = c.partition) :
      ((c.radius : ℝ) + 1) * c.connection / c.partition = 1 := by rw [h, div_self hz.ne']
  have trace : c.divergent → c.terminalTrace = 1 := terminalLaw.2.mpr
  have closed : c.closedBudget → c.budget / c.cutoffRadius ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro h
    exact ⟨div_nonneg hb (sq_nonneg _), (div_le_one (sq_pos_of_pos hr)).mpr h⟩
  refine ⟨⟨root, trace, closed⟩, ?_, ⟨trace, closed⟩, ?_⟩
  · intro _ hz h
    exact ⟨by linarith only [h], root hz h⟩
  · intro hz h _ htrace
    exact (root hz h).trans htrace.symm

end AttackOnStokes.Bridges.M11_3

#print axioms AttackOnStokes.Bridges.M11_3.separateUnitBalances
