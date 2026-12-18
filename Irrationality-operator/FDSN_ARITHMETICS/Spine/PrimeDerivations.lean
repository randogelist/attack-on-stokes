import FDSP2_HYPERTRANSCENDENCE.Spine.PrimeLeibniz

/-!
# FDSN_ARITHMETICS — prime-indexed derivation interface

The source construction lives in the FDSP2 parent. This module exposes its
exact derivation contract as a named FDSN_ARITHMETICS endpoint.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- For every prime p, there is a complex-linear derivation of the
Dirichlet-convolution algebra whose coefficient at 1 extracts the
p-th arithmetic coefficient. -/
theorem FDSN_ARITHMETICS_PRIME_DERIVATION (p : Nat.Primes) :
    ∃ D : ArithmeticFunction ℂ →ₗ[ℂ] ArithmeticFunction ℂ,
      (∀ f g, D (f * g) = f * D g + g * D f) ∧
      (∀ f, D f 1 = f p.val) :=
  primeLeibniz p

end NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

end
