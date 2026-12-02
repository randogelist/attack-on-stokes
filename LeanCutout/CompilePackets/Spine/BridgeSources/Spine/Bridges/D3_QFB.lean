import Spine.Bridges.Prelude

/-! # D3-QFB · QFB_DIMENSIONAL_EXTENSION

Scope. Begin with the source’s unit T³, ν>0 and solenoidal mean-zero L² datum. For each distinct
target domain/dimension, state its energy class, LH existence and the estimates entering that
target’s tail. At τ_Q=0 choose a strictly positive restart when invoking the strict restart
statement.

Registered identity. τ_Q=‖a‖₂⁴/(8π²ν⁵); every unit-T³ LH path has a smooth tail from 2τ_Q and a
smooth tail, energy equality and unique future at each δ>τ_Q.

Proof status in the dossier. Open beyond the deductions below. Exact source theorem on unit T³.
Native overlap/gluing applies to a supplied compatible prefix on that same trajectory. Producing
such a prefix for all data and proving a new matched-tail law in other dimensions/domains remain
separate open obligations.

Dossier: endpoints/subspines/D3-QFB.md
-/

namespace AttackOnStokes.Bridges.D3_QFB

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  nu : ℝ
  size : A → ℝ
  unitTorusLH : A → X → Prop
  smoothTail : X → ℝ → Prop
  energyEquality : X → ℝ → Prop
  uniqueFuture : X → ℝ → Prop
  matched : A → X → ℝ → Prop
  globalRegular : A → Prop
  otherMatched : A → X → ℝ → Prop
  otherTail : A → X → ℝ → Prop
  otherGlobal : A → Prop
  otherWeakSolution : A → X → Prop
  otherEnergyEquality : X → ℝ → Prop
  otherUniqueFuture : X → ℝ → Prop

variable {A X : Type*} (ctx : Context A X)

/-- The waiting time for the fixed unforced unit-torus problem. -/
def Context.cutoff (a : A) : ℝ := ctx.size a ^ 4 / (8 * Real.pi ^ 2 * ctx.nu ^ 5)

/-- The exact unit-T³ root gives a quantified regular tail of every Leray–Hopf path from the same
datum. Inputs: QUASI_FEFFERMAN_B_COMPOSED, Q01_LERAY_HOPF_EXISTENCE,
EXACT_H1_ADMISSION_UNCONDITIONAL, TAIL_CONCLUSIONS_FROM_EXACT_ADMISSION,
Quasi_Fefferman_B_of_LH_existence, cutoff, safeCutoff. -/
def step1 : Prop :=
  ∀ a u, 0 < ctx.nu → ctx.unitTorusLH a u → ctx.smoothTail u (2 * ctx.cutoff a) ∧ ∀ t, ctx.cutoff a < t → ctx.smoothTail u
    t

/-- Each strict restart has its own energy equality and trace-level uniqueness. Inputs: S1,
TailEnergyEquality, UniqueFuture, Q12_POST_CUTOFF_TRACE_UNIQUENESS. -/
def step2 : Prop :=
  ∀ a u t, 0 < ctx.nu → ctx.unitTorusLH a u → ctx.cutoff a < t
    → ctx.energyEquality u t ∧ ctx.uniqueFuture u t

/-- A matched regular prefix and tail yield a single trajectory. Inputs: S2,
finite_cap_tail_overlap_of_same_path_ae, finite_cap_splice_global_smooth, UniqueFuture. -/
def step3 : Prop :=
  ∀ a u t, ctx.unitTorusLH a u → ctx.smoothTail u t → ctx.matched a u t → ctx.globalRegular a

/-- Changing domain or dimension changes the tail theorem that is required. -/
def step4 : Prop :=
  ∀ a u t, ctx.otherMatched a u t → ctx.otherTail a u t → ctx.otherGlobal a

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ a u, 0 < ctx.nu → ctx.unitTorusLH a u → ctx.smoothTail u (2 * ctx.cutoff a) ∧ ∀ t, ctx.cutoff a < t → ctx.smoothTail u
    t ∧ ctx.energyEquality u t ∧ ctx.uniqueFuture u t

/-- Stronger target awaiting the additional input or construction specified in the dossier. -/
def fullTarget : Prop :=
  ∀ a u, ctx.otherWeakSolution a u → ∃ cutoff : ℝ, 0 ≤ cutoff ∧ ∀ t, cutoff < t → ctx.otherTail a u
    t ∧ ctx.otherEnergyEquality u t ∧ ctx.otherUniqueFuture u t

theorem ofUnitTorusInputs (tail : step1 ctx) (restart : step2 ctx) : conclusion ctx := by
  intro a u hν path
  obtain ⟨coarse, strict⟩ := tail a u hν path
  exact ⟨coarse, fun t ht => ⟨strict t ht, restart a u t hν path ht⟩⟩

theorem globalOfMatchedRestart (tails : step1 ctx) (splice : step3 ctx) {a : A} {u : X} {t : ℝ}
    (hν : 0 < ctx.nu) (path : ctx.unitTorusLH a u) (ht : ctx.cutoff a < t)
    (matched : ctx.matched a u t) : ctx.globalRegular a :=
  splice a u t path ((tails a u hν path).2 t ht) matched

end

end AttackOnStokes.Bridges.D3_QFB
