import OddZetaConditional.Zeta3Native.BeukersCutout
import OddZetaConditional.Zeta3Native.BeukersSource.Basic

/-!
# Attach the retained Beukers proofs to the checked native interface

The source modules contain the analytic, polynomial, and integer-coefficient
proof bodies from the preserved original proof. This adapter identifies their
literal definitions with the already checked native definitions and constructs
`RetainedBeukersEndpoints` as a theorem. No source axiom is used here.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta3Native

theorem denominator_eq_beukersSource (n : ℕ) :
    denominator n = Zeta3Beukers.d (Finset.Icc 1 n) :=
  (Zeta3Beukers.denominator_eq_lcmUpto n).symm

theorem shiftedLegendre_eq_beukersSource (n : ℕ) :
    shiftedLegendre n = Zeta3Beukers.shiftedLegendre n := rfl

theorem beukersIntegral_eq_beukersSource (n : ℕ) :
    beukersIntegral n = Zeta3Beukers.JJ n := rfl

theorem beukersTripleIntegral_eq_beukersSource (n : ℕ) :
    beukersTripleIntegral n = Zeta3Beukers.JJ' n := rfl

/-- All retained source endpoints are supplied by their actual proof bodies. -/
theorem beukersEndpoints : RetainedBeukersEndpoints := by
  refine {
    linear_int := ?_
    integral_transfer := ?_
    positive := ?_
    upper_bound := ?_
  }
  · intro n
    obtain ⟨a, b, h⟩ := Zeta3Beukers.linear_int n
    refine ⟨a n, b n, ?_⟩
    simpa only [denominator_eq_beukersSource, beukersIntegral_eq_beukersSource,
      zetaThree, Zeta3Beukers.fun1, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast] using h
  · intro n
    simpa only [beukersIntegral_eq_beukersSource,
      beukersTripleIntegral_eq_beukersSource] using Zeta3Beukers.JJ_eq_form n
  · intro n
    simpa only [beukersIntegral_eq_beukersSource] using Zeta3Beukers.JJ_pos n
  · intro n
    simpa only [beukersIntegral_eq_beukersSource, zetaThree] using
      Zeta3Beukers.JJ_upper n

end Zeta3Native
