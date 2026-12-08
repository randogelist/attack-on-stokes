import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_03.SubAxiom_uncompiled

/-! AX02 native sub-axiom discharge candidate. Native elaboration pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Equal weights permit cancellation at strictly positive naturals. -/
theorem ax02_character_readout {i j : DirichletLIndex}
    (h : dirichletCoefficient i = dirichletCoefficient j)
    (hw : i.weight = j.weight) (n : ℕ) (hn : 0 < n) :
    i.primitive.character (n : ZMod i.primitive.modulus) =
      j.primitive.character (n : ZMod j.primitive.modulus) := by
  let d : ℂ := (n : ℂ) ^ (2 * j.weight + 1)
  have hd : d ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (ne_of_gt hn))
  have hr : i.primitive.character (n : ZMod i.primitive.modulus) / d =
      j.primitive.character (n : ZMod j.primitive.modulus) / d := by
    simpa only [dirichletCoefficient, hw, d] using congrFun h n
  calc
    i.primitive.character (n : ZMod i.primitive.modulus) =
        (i.primitive.character (n : ZMod i.primitive.modulus) / d) * d :=
          (div_mul_cancel₀ _ hd).symm
    _ = (j.primitive.character (n : ZMod j.primitive.modulus) / d) * d :=
          congrArg (fun z : ℂ => z * d) hr
    _ = j.primitive.character (n : ZMod j.primitive.modulus) :=
          div_mul_cancel₀ _ hd

/-- Positive-integer character readout supplied without a premise beyond
equal coefficients and equal weights. -/
theorem ax02_sub03_native : AX02_SUB03_CHARACTER_READOUT := by
  intro i j h hw
  change ∀ n : ℕ, 0 < n →
    i.primitive.character (n : ZMod i.primitive.modulus) =
      j.primitive.character (n : ZMod j.primitive.modulus)
  exact fun n hn => ax02_character_readout h hw n hn

end NumberTheory.FrontdoorSpecialisation2
