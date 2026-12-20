import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
Explicit theorem boundary for the classical one-derivation Ax–Schanuel theorem.
This is a Prop parameter, not a global axiom. Any conditional application must
supply an actual proof of this theorem (or a separately audited port).
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

/-- Exact one-derivation Ax–Schanuel input over an algebraically closed
constant field identified with the base field ℂ. -/
def AxOneDerivationTheorem.{u} : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] [Algebra ℂ K],
    ∀ (D : Derivation ℂ K K),
      (∀ z : K, D z = 0 → ∃ c : ℂ, algebraMap ℂ K c = z) →
      ∀ (n : ℕ), 0 < n →
        ∀ (x y : Fin n → K),
          (∀ i, y i ≠ 0) →
          (∀ i, D (y i) = y i * D (x i)) →
          (∀ q : Fin n → ℚ,
            (∑ i, (q i : ℂ) • x i) ∈ Set.range (algebraMap ℂ K) → q = 0) →
          (n + 1 : Cardinal) ≤
            Algebra.trdeg ℂ
              ↥(IntermediateField.adjoin ℂ
                (Set.range x ∪ Set.range y))

/-- Apply the exact external Ax theorem to one finite family. -/
theorem ax_trdeg_bound.{u}
    (hAx : AxOneDerivationTheorem.{u})
    {K : Type u} [Field K] [CharZero K] [Algebra ℂ K]
    (D : Derivation ℂ K K)
    (hconst : ∀ z : K, D z = 0 → ∃ c : ℂ, algebraMap ℂ K c = z)
    (n : ℕ) (hn : 0 < n) (x y : Fin n → K)
    (hy : ∀ i, y i ≠ 0)
    (hdy : ∀ i, D (y i) = y i * D (x i))
    (hmod : ∀ q : Fin n → ℚ,
      (∑ i, (q i : ℂ) • x i) ∈ Set.range (algebraMap ℂ K) → q = 0) :
    (n + 1 : Cardinal) ≤
      Algebra.trdeg ℂ
        ↥(IntermediateField.adjoin ℂ (Set.range x ∪ Set.range y)) :=
  hAx K D hconst n hn x y hy hdy hmod

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel
