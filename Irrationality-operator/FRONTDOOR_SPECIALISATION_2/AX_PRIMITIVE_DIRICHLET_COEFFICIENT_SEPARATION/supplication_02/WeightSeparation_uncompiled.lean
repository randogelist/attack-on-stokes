import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_02.SubAxiom_uncompiled
import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

/-! AX02 native sub-axiom discharge candidate. Native elaboration pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Evaluate at the common residue-one integer m*t+1. -/
theorem ax02_weight_eq {i j : DirichletLIndex}
    (h : dirichletCoefficient i = dirichletCoefficient j) :
    i.weight = j.weight := by
  let a : ℕ := i.primitive.modulus * j.primitive.modulus + 1
  have ha : 2 ≤ a := by
    have hp := Nat.mul_pos i.primitive.modulus_pos j.primitive.modulus_pos
    dsimp [a]
    omega
  have hi : (a : ZMod i.primitive.modulus) = 1 := by
    simp only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      ZMod.natCast_self, zero_mul, zero_add]
  have hj : (a : ZMod j.primitive.modulus) = 1 := by
    simp only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      ZMod.natCast_self, mul_zero, zero_add]
  have hr : 1 / (a : ℂ) ^ (2 * i.weight + 1) =
      1 / (a : ℂ) ^ (2 * j.weight + 1) := by
    simpa only [dirichletCoefficient, hi, hj, map_one] using congrFun h a
  have hc : (a : ℂ) ^ (2 * i.weight + 1) =
      (a : ℂ) ^ (2 * j.weight + 1) := by
    have h' := congrArg (fun z : ℂ => z⁻¹) hr
    simpa only [one_div, inv_inv] using h'
  have hcast : ((a ^ (2 * i.weight + 1) : ℕ) : ℂ) =
      ((a ^ (2 * j.weight + 1) : ℕ) : ℂ) := by
    simpa only [Nat.cast_pow] using hc
  have hnat : a ^ (2 * i.weight + 1) = a ^ (2 * j.weight + 1) :=
    Nat.cast_inj.mp hcast
  have he := (Nat.pow_right_injective ha) hnat
  omega

/-- Weight separation from one common residue-one evaluation. -/
theorem ax02_sub02_native : AX02_SUB02_WEIGHT_SEPARATION := by
  intro i j h
  exact ax02_weight_eq h

end NumberTheory.FrontdoorSpecialisation2
