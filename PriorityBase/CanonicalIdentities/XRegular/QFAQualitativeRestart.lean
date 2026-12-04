import XRegular.QNSEDRestartClosure

/-! Stronger conditional receiving theorem: lower the tail assumptions
from arbitrary L² data to the existing calibrated subcritical H¹ restart
class. The native restart assembler supplies the sharp original clock,
zero datum, exact trace and time-translation bookkeeping. No unfinished
BottomUp comparison or smoothing proof module is imported. -/
namespace AttackOnStokes.QFAEquivalence3.Qualitative

open MethbokeAddon.QuasiFeffermanA
open PhysicalRoot QFA.Representation

/-- U05 for nonzero data. The existing native assembler handles zero. -/
def NonzeroWeakExistence : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum, a.val ≠ 0 →
    ∃ (u : Velocity) (G : WeakGradient), LerayHopf ν a.val u G

/-- A clause required only on the exact native subcritical restart class. -/
def SubcriticalClause
    (P : ℝ → Velocity → WeakGradient → ℝ → Prop) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ d : PhysicalH1Sigma,
    velocityEnergy (d.val 0) * gradientEnergy (fun j => d.val j.succ) <
      productThreshold restartParameter ν →
    ∀ (u : Velocity) (G : WeakGradient), LerayHopf ν (d.val 0) u G →
      ∀ δ : ℝ, 0 < δ → P ν u G δ

/-- S03/S04, R02e and R02f remain explicit, independently dischargeable
hypotheses; the existing native restart theorem lifts them to the entire
original L² class at its frozen strict cutoff. -/
theorem QFA3_QUALITATIVE_FROM_SUBCRITICAL
    (existsPath : NonzeroWeakExistence)
    (smooth : SubcriticalClause (fun ν u _ δ => HasSmoothTail ν u δ))
    (energy : SubcriticalClause TailEnergyEquality)
    (future : SubcriticalClause UniqueFuture) :
    PhysicalRoot.QuasiFeffermanA := by
  apply physicalQFA_of_subcriticalH1_tails existsPath
  intro ν hν d hd u G hu δ hδ
  exact ⟨smooth ν hν d hd u G hu δ hδ,
    energy ν hν d hd u G hu δ hδ, future ν hν d hd u G hu δ hδ⟩

#check @QFA3_QUALITATIVE_FROM_SUBCRITICAL
#print axioms QFA3_QUALITATIVE_FROM_SUBCRITICAL

end AttackOnStokes.QFAEquivalence3.Qualitative
