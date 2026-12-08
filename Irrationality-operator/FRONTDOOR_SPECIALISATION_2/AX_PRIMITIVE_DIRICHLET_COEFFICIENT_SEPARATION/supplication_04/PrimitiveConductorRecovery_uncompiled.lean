import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_04.SubAxiom_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_03.CharacterReadout_uncompiled
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.ZMod.Basic

/-! AX02 native sub-axiom discharge candidate. Native elaboration pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Compare common-level lifts on units and recover primitive conductors. -/
theorem ax02_sub04_native : AX02_SUB04_PRIMITIVE_CONDUCTOR_RECOVERY := by
  intro i j hr
  change ∀ n : ℕ, 0 < n →
    i.primitive.character (n : ZMod i.primitive.modulus) =
      j.primitive.character (n : ZMod j.primitive.modulus) at hr
  let Q : ℕ := i.primitive.modulus * j.primitive.modulus
  have hQ : 0 < Q := Nat.mul_pos i.primitive.modulus_pos j.primitive.modulus_pos
  letI : NeZero Q := ⟨ne_of_gt hQ⟩
  have hmi : i.primitive.modulus ∣ Q := ⟨j.primitive.modulus, rfl⟩
  have hmj : j.primitive.modulus ∣ Q := ⟨i.primitive.modulus, Nat.mul_comm _ _⟩
  have hlift : DirichletCharacter.changeLevel hmi i.primitive.character =
      DirichletCharacter.changeLevel hmj j.primitive.character := by
    apply MulChar.ext
    intro u
    let n : ℕ := (u : ZMod Q).val + Q
    have hn : 0 < n := by
      dsimp [n]
      omega
    have hu : (n : ZMod Q) = (u : ZMod Q) := by
      simp only [n, Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_zmod_val]
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hmi u,
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ hmj u, ← hu,
      ZMod.cast_natCast (R := ZMod i.primitive.modulus) hmi n,
      ZMod.cast_natCast (R := ZMod j.primitive.modulus) hmj n]
    exact hr n hn
  calc
    i.primitive.modulus = i.primitive.character.conductor :=
      ((DirichletCharacter.isPrimitive_def i.primitive.character).mp
        i.primitive.isPrimitive).symm
    _ = (DirichletCharacter.changeLevel hmi i.primitive.character).conductor :=
      (DirichletCharacter.conductor_changeLevel i.primitive.character hmi).symm
    _ = (DirichletCharacter.changeLevel hmj j.primitive.character).conductor :=
      congrArg (fun χ : DirichletCharacter ℂ Q => χ.conductor) hlift
    _ = j.primitive.character.conductor :=
      DirichletCharacter.conductor_changeLevel j.primitive.character hmj
    _ = j.primitive.modulus :=
      (DirichletCharacter.isPrimitive_def j.primitive.character).mp
        j.primitive.isPrimitive

/-- Compatibility theorem obtained by composing the two native discharges. -/
theorem ax02_primitive_modulus_eq {i j : DirichletLIndex}
    (h : dirichletCoefficient i = dirichletCoefficient j)
    (hw : i.weight = j.weight) :
    i.primitive.modulus = j.primitive.modulus :=
  ax02_sub04_native i j (ax02_sub03_native i j h hw)

end NumberTheory.FrontdoorSpecialisation2
