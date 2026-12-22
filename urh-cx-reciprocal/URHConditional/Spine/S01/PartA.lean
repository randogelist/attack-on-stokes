import URHConditional.Spine.S01.main
import URHConditional.Spine.S01.Spine.Pair

/-! The exact frozen target, retaining all eight sectors. -/
set_option autoImplicit false
namespace URHConditional.S01Core.Full

abbrev PartATarget {F : TheEndOfRH.RHFamilyData}
    (P : Providers F) : Prop :=
  URHConditional.PartA (C₀ P)

variable {F : TheEndOfRH.RHFamilyData}

theorem partATarget_iff_pass (P : Providers F) :
    PartATarget P ↔
      ∀ i (m₀ : ℕ), ∃ m : ℕ, m₀ ≤ m ∧ Pass (C₀ P i) m :=
  Iff.rfl

theorem partATarget_iff_mixed (P : Providers F)
    (size : ∀ x, (profile P x).Bounded) :
    PartATarget P ↔ ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
      (profile P x).bound ≤ m → ∀ w : Fin m → ℤ, (∃ i j, w i * w j < 0) →
        0 ≤ block (profile P x).toCode (2*m) (fun i => (w i : ℚ)) :=
  mixed_sign_iff P size

open TheEndOfRH

def OnPair {m : ℕ} (w : Fin m → ℤ) : Prop :=
  ∃ i j : Fin m, ∀ k, k ≠ i → k ≠ j → w k = 0

def PairPass (e : EulerData) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ w : Fin m → ℤ, OnPair w →
    0 ≤ block e.toCode (2*m) (fun k => (w k : ℚ))

theorem pairPass_of_bound (e : EulerData) (size : e.Bounded)
    (hb : 32 * e.bound ≤ e.bias) (hp : e.pole ≤ e.bias) : PairPass e := by
  rintro m hm w ⟨i,j,hw⟩
  have hc := e.controlled size
  exact pair_block_nonneg _ m (sample_step hc hb hp m hm)
    (fun l => sample_pos hc (show e.bound ≤ e.bias by omega) (2*m) l (by omega))
    w i j hw

theorem character_parameters (D : PrimitiveDirichletFactor) :
    32 * (character D).bound ≤ (character D).bias ∧
      (character D).pole ≤ (character D).bias := by
  change 32 * 1 ≤ 32 * (D.modulus + 2) ∧
    (if D.modulus = 1 then 1 else 0) ≤ 32 * (D.modulus + 2)
  split <;> omega

theorem field_parameters (x : LiteralDedekindValue) :
    32 * (fieldRow x).bound ≤ (fieldRow x).bias ∧
      (fieldRow x).pole ≤ (fieldRow x).bias := by
  let w := Classical.choice (hasModel x)
  letI : Field w.K := w.fieldInst
  letI : NumberField w.K := w.numberInst
  change 32 * (Module.finrank ℚ w.K + 1) ≤
    32 * (Module.finrank ℚ w.K + (NumberField.discr w.K).natAbs + 1) ∧
    1 ≤ 32 * (Module.finrank ℚ w.K + (NumberField.discr w.K).natAbs + 1)
  omega

theorem character_pair (D : PrimitiveDirichletFactor) : PairPass (character D) :=
  pairPass_of_bound _ (character_bounded D) (character_parameters D).1 (character_parameters D).2

theorem field_pair (x : LiteralDedekindValue) : PairPass (fieldRow x) :=
  pairPass_of_bound _ (fieldRow_bounded x) (field_parameters x).1 (field_parameters x).2

theorem LocalFactors.strong_bias (L : LocalFactors) : 32 * L.profile.bound ≤ L.profile.bias := by
  change 32 * (L.degreeBound + 1) ≤ 32 * (L.degreeBound + L.conductor + L.archBound + 1)
  omega

theorem strong_bias (P : Providers F) :
    ∀ x, 32 * (profile P x).bound ≤ (profile P x).bias := by
  rintro ⟨tag,x⟩
  cases tag with
  | original => exact (character_parameters x).1
  | grand => exact (P.grand x).strong_bias
  | generalHecke => exact (P.generalHecke x).strong_bias
  | representedDedekind => exact (field_parameters x).1
  | literalDedekind => exact (field_parameters x).1
  | finiteHecke => exact (P.finiteHecke x).strong_bias
  | dirichlet => exact (character_parameters x).1
  | motivic => exact (P.motivic x).strong_bias

/-- With the indicated pole bound a possible negative witness needs at least
three nonzero coordinates. All rows and all eligible dimensions are retained. -/
def Remaining (P : Providers F) : Prop :=
  ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
    (profile P x).bound ≤ m → ∀ w : Fin m → ℤ, (∃ i j, w i * w j < 0) →
      ¬ OnPair w → 0 ≤ block (profile P x).toCode (2*m) (fun k => (w k : ℚ))

theorem partATarget_iff_remaining (P : Providers F)
    (size : ∀ x, (profile P x).Bounded)
    (pole : ∀ x, (profile P x).pole ≤ (profile P x).bias) :
    PartATarget P ↔ Remaining P := by
  rw [partATarget_iff_mixed P size]
  constructor
  · exact fun h x m hm hd w hs _ => h x m hm hd w hs
  · intro h x m hm hd w hs
    by_cases hw : OnPair w
    · exact pairPass_of_bound (profile P x) (size x) (strong_bias P x) (pole x) m hm w hw
    · exact h x m hm hd w hs hw

end URHConditional.S01Core.Full

#print axioms URHConditional.S01Core.Full.partATarget_iff_pass
#print axioms URHConditional.S01Core.Full.partATarget_iff_mixed
#print axioms URHConditional.S01Core.Full.character_pair
#print axioms URHConditional.S01Core.Full.field_pair
#print axioms URHConditional.S01Core.Full.partATarget_iff_remaining
