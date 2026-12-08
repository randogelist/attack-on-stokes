import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_02.WeightSeparation_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_04.PrimitiveConductorRecovery_uncompiled

/-! AX02 initial source construction. Native elaboration pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Recover the full dependent primitive-character and weight index. -/
theorem ax02_coefficient_injective : Function.Injective dirichletCoefficient := by
  intro i j h
  have hw := ax02_weight_eq h
  have hm := ax02_primitive_modulus_eq h hw
  have hr : ∀ n : ℕ, 0 < n →
      i.primitive.character (n : ZMod i.primitive.modulus) =
      j.primitive.character (n : ZMod j.primitive.modulus) :=
    fun n hn => ax02_character_readout h hw n hn
  rcases i with ⟨⟨m, hmpos, χ, hχ⟩, k, hk⟩
  rcases j with ⟨⟨t, htpos, ψ, hψ⟩, l, hl⟩
  change m = t at hm
  change k = l at hw
  subst t
  subst l
  have hchar : χ = ψ := by
    letI : NeZero m := ⟨Nat.ne_of_gt hmpos⟩
    apply MulChar.ext'
    intro x
    let n : ℕ := x.val + m
    have hn : 0 < n := by
      dsimp [n]
      omega
    have hx : (n : ZMod m) = x := by
      simp only [n, Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_zmod_val]
    have he : χ (n : ZMod m) = ψ (n : ZMod m) := hr n hn
    simpa only [hx] using he
  subst ψ
  rfl

end NumberTheory.FrontdoorSpecialisation2
