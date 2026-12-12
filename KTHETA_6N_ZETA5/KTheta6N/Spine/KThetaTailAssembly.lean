import KTheta6N.Spine.KThetaTailPoleSum
import KTheta6N.Spine.P2High

/-!
# Tail determinant assembly (candidate)

The concrete pole sum has its own candidate proof in `KThetaTailPoleSum`.
The only explicitly retained mathematical hypothesis below is p-integrality
of the actual polynomial-quotient moments. No local Lean compilation or
axiom audit was performed. This module does not claim the quotient premise.
-/

open Polynomial Finset Filter
open scoped BigOperators

namespace KTheta.TailAssembly
noncomputable section

/-- Expansion of one actual pencil entry into its quotient moment and the
retained affine pole contributions. -/
theorem pencil_eq_pole_sum (n : ℕ) (i j : Fin (6*n)) :
    Family.pencil n i j =
      C (Family.polyMoment (Family.quotient n (i.val+j.val))) +
        ∑ a ∈ Family.poles n, TailPoleSum.poleTerm n a (i.val+j.val) := by
  classical
  have hP (a : ℕ) : Apery.poleValue a =
      C ((a : ℚ)^4) * X + C (Family.poleConst a) := by
    rw [NormMiddle.poleConst_eq]
    simp only [Apery.poleValue, Polynomial.C_add, Polynomial.C_sub,
      Polynomial.C_mul, Polynomial.C_neg]
    ring
  rw [NormMiddle.pencil_entry, NormMiddle.muX_monomial]
  simp only [Family.slopeMoment, Family.constMoment, TailPoleSum.poleTerm,
    hP, Polynomial.C_add, Polynomial.C_mul, map_sum, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have hs : (∑ a ∈ Family.poles n, X *
      (C (Family.residue n a) * C (Family.node a ^ (i.val+j.val)) *
        C ((a : ℚ)^4))) =
      ∑ a ∈ Family.poles n,
        C (Family.residue n a) * C (Family.node a ^ (i.val+j.val)) *
          (C ((a : ℚ)^4) * X) := by
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hs]
  ring

/-- The single remaining scalar moment input for this assembly. -/
def QuotientMomentsIntegral : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 12*n < p →
    ∀ k : ℕ, k ≤ 12*n-2 →
      Apery.VG p (Family.polyMoment (Family.quotient n k)) 0

/-- The full frozen tail coefficient input follows from integrality of the
concrete quotient moments, assuming all imported candidate proofs compile.
No Bernoulli denominator bound is assumed implicitly. -/
theorem tailCoefficients_of_quotientMoments
    (hQ : QuotientMomentsIntegral) : CustomChain.TailCoefficients := by
  apply P2High.tail_coefficients_of_raw
  filter_upwards [hQ, eventually_ge_atTop (2:ℕ)] with n hn hn2
  intro p hp htail
  letI : Fact p.Prime := ⟨hp⟩
  apply P2High.delta_integral_of_pencil
  intro i j
  rw [pencil_eq_pole_sum n i j]
  apply Apery.GV.add
  · apply Apery.GV.C
    apply hn p hp htail
    have hi := i.isLt
    have hj := j.isLt
    omega
  · exact TailPoleSum.pole_sum_integral n p (i.val+j.val) hn2 htail

end
end KTheta.TailAssembly
