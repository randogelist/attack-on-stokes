import SO3Transfer.Spine.Systems

/-! Local statement-only mirror of the problem by @theopavlove.
Source revision d5faf21fcd7389fef05b2f7083e6106f39edd49b, file
statements/wpc-langlands-functoriality.lean. See README.md for scope.
The universal target is a definition here. It carries no proof assumption. -/
namespace SO3Transfer.Catalogue
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

structure FunctorialityData (F : Type) [Field F] [NumberField F] where
  Place : Type
  AutomorphicH : Type
  AutomorphicG : Type
  DualH : Type
  DualG : Type
  lHom : DualH → DualG
  unramifiedH : Place → AutomorphicH → Prop
  unramifiedG : Place → AutomorphicG → Prop
  satakeH : Place → AutomorphicH → DualH
  satakeG : Place → AutomorphicG → DualG
variable {F : Type} [Field F] [NumberField F]
def IsTransfer (D : FunctorialityData F) (π : D.AutomorphicH) (Pi : D.AutomorphicG) : Prop :=
  ∃ S : Set D.Place, S.Finite ∧
    ∀ v : D.Place, v ∉ S → D.unramifiedH v π →
      D.unramifiedG v Pi ∧ D.lHom (D.satakeH v π) = D.satakeG v Pi

def Claim : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] (D : FunctorialityData L) (π : D.AutomorphicH),
    ∃ P : D.AutomorphicG, IsTransfer D π P

abbrev PrimePlace := {p : ℕ // p.Prime}

/-- The source consists of the trivial character on the ideles of ℚ. -/
abbrev TrivialCharacter := {χ : (ℝ × FiniteRing)ˣ →* ℂˣ // ∀ x, χ x = 1}

def source : TrivialCharacter := ⟨1, fun _ => rfl⟩

def dataQ : FunctorialityData ℚ where
  Place := PrimePlace
  AutomorphicH := TrivialCharacter
  AutomorphicG := CompactSystem
  DualH := ℂˣ
  DualG := SL(2, ℂ)
  lHom := fun z => dualMap z
  unramifiedH := fun _ _ => True
  unramifiedG := fun v P => v.val ∉ P.exc
  satakeH := fun _ _ => 1
  satakeG := fun v P => P.param v.val

theorem dataQ_inhabited :
    Nonempty dataQ.AutomorphicH ∧ Nonempty dataQ.AutomorphicG :=
  ⟨⟨source⟩, ⟨constantSystem⟩⟩

theorem dataQ_no_transfer (P : CompactSystem) : ¬ IsTransfer dataQ source P := by
  rintro ⟨S, hS, h⟩
  apply P.no_transfer
  let prime : dataQ.Place → ℕ := fun v => (show PrimePlace from v).val
  refine ⟨prime '' S, hS.image prime, ?_⟩
  intro p hp hbad
  let v : dataQ.Place := (⟨p, hp⟩ : PrimePlace)
  have hv : v ∉ S := fun e => hbad ⟨v, e, rfl⟩
  have he : dualMap 1 = P.param p := (h v hv trivial).2
  exact (matches_iff _).mpr (he.symm.trans dualMap_one)

theorem refutation : ¬ Claim := by
  intro h
  obtain ⟨P, hP⟩ := h dataQ source
  exact dataQ_no_transfer P hP

end
end SO3Transfer.Catalogue
