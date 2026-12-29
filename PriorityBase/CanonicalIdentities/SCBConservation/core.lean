import SCBConservation.Spine.Transfer
import SCBConservation.Spine.Closed
import SCBConservation.Spine.Standard

/-!
Derivability over ZFC, ZFC + CH and ZFC + GCH. A pair of
biconditionals is used so that no nested propositional equivalence
can be mistaken for three-way agreement.
-/
set_option autoImplicit false
namespace SCBConservation

def SameProofStrength (p : F) : Prop :=
  (Proves ZFC_GCH p ↔ Proves ZFC_CH p) ∧ (Proves ZFC_CH p ↔ Proves ZFC p)

theorem semantic_chain {s : F} (R : Representation s) (L : ConstructibleCore) :
    (Entails ZFC_GCH s ↔ Entails ZFC_CH s) ∧ (Entails ZFC_CH s ↔ Entails ZFC s) := by
  have hc := R.semantic L.forCH
  have hg := R.semantic L.forGCH
  exact ⟨hg.trans hc.symm, hc⟩

theorem conservation {s : F} (R : Representation s) (complete : BaseCompleteness)
    (L : ConstructibleCore) : SameProofStrength s := by
  have hc := R.remove complete L.forCH
  have hg := R.remove complete L.forGCH
  exact ⟨hg.trans hc.symm, hc⟩

/-- Transfer nonexistence proofs as well, using the other direction of
the HF coverage. This makes no assertion of decidability in ZFC. -/
theorem remove_negative {s a : F} (R : Representation s) (complete : BaseCompleteness)
    (cov : CoverFor a) : Proves (extend ZFC a) s.neg ↔ Proves ZFC s.neg := by
  classical
  refine ⟨?_, fun h => h.extendBy a⟩
  intro h
  have hc : s.neg.Closed := by
    intro i hi
    have h' : F.free i s ∨ False := hi
    exact h'.elim (R.closed i) (fun hn => hn)
  apply complete _ hc
  intro M hm ρ
  apply (eval_neg _ _ _).mpr
  intro hs
  obtain ⟨N, hn, _, e⟩ := cov M hm
  let σ : Env N := fun _ => N.point
  have hf := R.reflectFrom (models_base hn) hm e (holds_of_closed R.closed ρ hs)
  exact (eval_neg N σ s).mp (h.sound N hn σ) (hf σ)

theorem negative_conservation {s : F} (R : Representation s)
    (complete : BaseCompleteness) (L : ConstructibleCore) : SameProofStrength s.neg := by
  have hc := remove_negative R complete L.forCH
  have hg := remove_negative R complete L.forGCH
  exact ⟨hg.trans hc.symm, hc⟩

/-- For the finite-experiment presentation, the only external inputs
to the logical argument are completeness and the inner-model theorem. -/
theorem arithmetic_chain (D : Test) (complete : BaseCompleteness)
    (L : ConstructibleCore) :
    (Proves ZFC_GCH D.statement ↔ Proves ZFC_CH D.statement) ∧
    (Proves ZFC_CH D.statement ↔ Proves ZFC D.statement) :=
  conservation D.representation complete L

/-- If S is presented directly in the language of sets, a syntactic
base-theory proof of its equivalence with the code is enough. -/
def Test.identify (D : Test) {s : F} (hs : s.Closed)
    (hz : Proves ZFC (s.bi D.statement)) : Representation s where
  closed := hs
  arithmetic := D.body
  noParams := D.closed
  identifies := hz.sound

theorem identified_chain (D : Test) {s : F} (hs : s.Closed)
    (hz : Proves ZFC (s.bi D.statement))
    (complete : BaseCompleteness) (L : ConstructibleCore) :
    (Proves ZFC_GCH s ↔ Proves ZFC_CH s) ∧
    (Proves ZFC_CH s ↔ Proves ZFC s) :=
  conservation (D.identify hs hz) complete L

end SCBConservation
