import KTheta6N.Spine.KTHETA_SMALL_PRIME_STEP2
import KTheta6N.Spine.S3Denomial
import KTheta6N.Spine.S3Shift
import KTheta6N.Spine.S3Row
import KTheta6N.Spine.S3FactorProduct

/- Candidate assembly: both the diagonal product and row identities remain
explicit inputs. The imported candidate theorems require external checking. -/
open Filter
namespace KTheta.SmallStep3
noncomputable section

def RemainingFiniteInputs (n : ℕ) : Prop :=
  (∀ a : ℕ, 1 ≤ a → FactorProduct.signedProduct a a =
    FactorProduct.factorialValue a a) ∧
  (∀ a : ℕ, SmallStep2.Assembly.RelevantNode n a → ∀ i : Fin (6*n),
    i.val ≠ 0 → SmallStep2.Values.RowBinomial i.val a)

theorem finiteIdentities_of_remaining (n : ℕ) (h : RemainingFiniteInputs n) :
    SmallStep2.Assembly.FiniteIdentities n := by
  refine ⟨?_, ?_, h.2, ?_⟩
  · exact Pole.poleDerivativeFormula_of_squaredPoleProductFormula (8*n)
      (FactorProduct.squaredPoleProductFormula_of_diagonal (8*n) h.1)
  · intro a ha
    exact Denomial.denominatorBinomial n a
  · intro m hm
    exact Shifted.shiftedDenominatorIdentity n m

theorem frozenSmall_of_remaining
    (h : ∀ᶠ n : ℕ in atTop, RemainingFiniteInputs n) :
    CustomSmall.FrozenSmallCoefficientBound := by
  apply SmallStep2.Assembly.frozenSmall_of_finiteIdentities
  filter_upwards [h] with n hn
  exact finiteIdentities_of_remaining n hn

end
end KTheta.SmallStep3
