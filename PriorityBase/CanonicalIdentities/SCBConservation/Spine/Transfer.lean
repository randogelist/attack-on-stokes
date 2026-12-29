import SCBConservation.Spine.Deduction
import SCBConservation.Spine.Arithmetic

/-!
The transfer argument never postulates a model of ZFC or presumes its
consistency. Every construction starts with a model supplied as an argument.
-/
set_option autoImplicit false
namespace SCBConservation

/-- The portion of Gödel's constructibility theorem used here. Take N to
be the internal L of M. No theorem about SCB, proof predicate, or
arithmetic sentence is a field of this hypothesis. -/
def ConstructibleCore : Prop :=
  ∀ M : World, Models M ZFC → ∃ N : World,
    Models N ZFC ∧ Holds N CH ∧ Holds N GCH ∧ HF.Covered M N ∧ HF.Covered N M

def CoverFor (a : F) : Prop :=
  ∀ M : World, Models M ZFC → ∃ N : World,
    Models N (extend ZFC a) ∧ HF.Covered M N ∧ HF.Covered N M

theorem ConstructibleCore.forCH (L : ConstructibleCore) : CoverFor CH := by
  intro M hm
  obtain ⟨N, hn, hc, _, e, f⟩ := L M hm
  exact ⟨N, models_extend hn hc, e, f⟩

theorem ConstructibleCore.forGCH (L : ConstructibleCore) : CoverFor GCH := by
  intro M hm
  obtain ⟨N, hn, _, hg, e, f⟩ := L M hm
  exact ⟨N, models_extend hn hg, e, f⟩

theorem models_base {M : World} {a : F} (h : Models M (extend ZFC a)) :
    Models M ZFC := fun p hp => h p (Or.inl hp)

namespace Representation
variable {s : F}

theorem agree (R : Representation s) {M : World} (hm : Models M ZFC) :
    Holds M s ↔ Holds M (HF.sentence R.arithmetic) := by
  have he (ρ : Env M) := (eval_bi M ρ _ _).mp (R.identifies M hm ρ)
  exact ⟨fun h ρ => (he ρ).mp (h ρ), fun h ρ => (he ρ).mpr (h ρ)⟩

/-- Reflect the same sentence from one inner model to its ambient model. -/
theorem reflectFrom (R : Representation s) {M N : World} (hm : Models M ZFC)
    (hn : Models N ZFC) (e : HF.Covered M N) (hs : Holds N s) : Holds M s :=
  (R.agree hm).mpr
    (HF.reflect_sentence e R.noParams ((R.agree hn).mp hs))

theorem semantic (R : Representation s) {a : F} (cov : CoverFor a) :
    Entails (extend ZFC a) s ↔ Entails ZFC s := by
  constructor
  · intro h M hm
    obtain ⟨N, hn, e, _⟩ := cov M hm
    exact R.reflectFrom hm (models_base hn) e (h N hn)
  · intro h M hm
    exact h M (models_base hm)

/-- A countermodel of the base implication can be chosen to satisfy
the continuum axiom. Neither side asserts that a countermodel exists. -/
theorem countermodel (R : Representation s) {a : F} (cov : CoverFor a)
    {M : World} (hm : Models M ZFC) (h : ¬ Holds M s) :
    ∃ N : World, Models N (extend ZFC a) ∧ ¬ Holds N s := by
  obtain ⟨N, hn, e, _⟩ := cov M hm
  exact ⟨N, hn, fun hs => h (R.reflectFrom hm (models_base hn) e hs)⟩

/-- Syntactic conservation. Only the reverse passage from validity
to a ZFC derivation uses first-order completeness. -/
theorem remove (R : Representation s) (complete : BaseCompleteness)
    {a : F} (cov : CoverFor a) :
    Proves (extend ZFC a) s ↔ Proves ZFC s := by
  exact ⟨fun h => complete s R.closed ((R.semantic cov).mp h.sound),
    fun h => h.extendBy a⟩

end Representation
end SCBConservation
