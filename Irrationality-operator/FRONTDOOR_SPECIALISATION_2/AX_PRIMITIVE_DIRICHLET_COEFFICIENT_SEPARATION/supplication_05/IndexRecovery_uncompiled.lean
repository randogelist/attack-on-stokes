import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_05.SubAxiom_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_02.WeightSeparation_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_04.PrimitiveConductorRecovery_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.«main-endpoints».ConditionalProvider_uncompiled

/-! AX02 native sub-axiom discharge candidate. Native elaboration pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Equal weights, equal primitive moduli, and positive character readout
identify the original dependent index by character extensionality. -/
theorem ax02_sub05_native : AX02_SUB05_INDEX_RECOVERY := by
  intro i j hw hm hr
  rcases i with ⟨⟨m, hmpos, χ, hχ⟩, k, hk⟩
  rcases j with ⟨⟨t, htpos, ψ, hψ⟩, l, hl⟩
  change m = t at hm
  change k = l at hw
  subst t
  subst l
  change ∀ n : ℕ, 0 < n → χ (n : ZMod m) = ψ (n : ZMod m) at hr
  have hchar : χ = ψ := by
    letI : NeZero m := ⟨ne_of_gt hmpos⟩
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


/-- Compatibility theorem; it uses the conditional injectivity subspine. -/
theorem ax02_coefficient_injective : Function.Injective dirichletCoefficient :=
  ax02_injective_of_subaxioms ax02_sub02_native ax02_sub03_native
    ax02_sub04_native ax02_sub05_native

end NumberTheory.FrontdoorSpecialisation2
