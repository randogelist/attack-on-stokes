import MethbokeAddon.QuasiFeffermanA.PhysicalRoot

/-! Conditional QFA at exactly the frozen physical qualitative strength.
This deliberately small receiving endpoint separates four analytic inputs.
No input is an axiom, and neither a different root nor a later cutoff is used.
The native restart reduction lives in QFAQualitativeRestart. -/
namespace AttackOnStokes.QFAEquivalence3.Qualitative

open MethbokeAddon.QuasiFeffermanA
open PhysicalRoot

/-- U05: full-volume native weak existence, with the exact original datum. -/
def WeakExistence : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum,
    ∃ (u : Velocity) (G : WeakGradient), LerayHopf ν a.val u G

/-- S: an exact smooth velocity and normalized pressure at each strict restart. -/
def SmoothAfterCutoff : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum,
    ∀ (u : Velocity) (G : WeakGradient), LerayHopf ν a.val u G →
      ∀ δ : ℝ, cutoff ν a.val < δ → HasSmoothTail ν u δ

/-- E: exact tail energy identity using the original gradient. -/
def EnergyAfterCutoff : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum,
    ∀ (u : Velocity) (G : WeakGradient), LerayHopf ν a.val u G →
      ∀ δ : ℝ, cutoff ν a.val < δ → TailEnergyEquality ν u G δ

/-- F: native translated Leray–Hopf membership and every-rival uniqueness. -/
def FutureAfterCutoff : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum,
    ∀ (u : Velocity) (G : WeakGradient), LerayHopf ν a.val u G →
      ∀ δ : ℝ, cutoff ν a.val < δ → UniqueFuture ν u G δ

/-- All four independent providers imply the frozen full physical QFA
proposition. This is a conditional receiving theorem, not an unconditional
proof of any of its inputs. -/
theorem QFA3_QUALITATIVE_CONDITIONAL
    (existsPath : WeakExistence)
    (smooth : SmoothAfterCutoff)
    (energy : EnergyAfterCutoff)
    (future : FutureAfterCutoff) :
    PhysicalRoot.QuasiFeffermanA := by
  intro ν hν a
  refine ⟨existsPath ν hν a, ?_⟩
  intro u G hu δ hδ
  exact ⟨smooth ν hν a u G hu δ hδ,
    energy ν hν a u G hu δ hδ, future ν hν a u G hu δ hδ⟩

#check @QFA3_QUALITATIVE_CONDITIONAL
#print axioms QFA3_QUALITATIVE_CONDITIONAL

end AttackOnStokes.QFAEquivalence3.Qualitative
