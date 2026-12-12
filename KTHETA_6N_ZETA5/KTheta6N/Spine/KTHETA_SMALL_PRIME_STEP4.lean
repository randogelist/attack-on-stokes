import KTheta6N.Spine.KTHETA_SMALL_PRIME_STEP3
import KTheta6N.Spine.S4Diagonal
import KTheta6N.Spine.S4Row

/- Candidate bridge: the remaining row-factorial evaluation is explicit. -/
open Filter
namespace KTheta.SmallStep4
noncomputable section

def RemainingRowFactorial (n : ℕ) : Prop :=
  ∀ a : ℕ, SmallStep2.Assembly.RelevantNode n a → ∀ i : Fin (6*n),
    0 < i.val → i.val ≤ a → Row.RowFactorialForm i.val a

theorem remainingFiniteInputs_of_rowFactorial (n : ℕ)
    (h : RemainingRowFactorial n) : SmallStep3.RemainingFiniteInputs n := by
  refine ⟨Diagonal.diagonal_factorial, ?_⟩
  intro a ha i hi
  have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
  by_cases hlt : a < i.val
  · exact SmallStep3.Row.rowBinomial_of_lt i.val a hipos hlt
  · exact Row.rowBinomial_of_factorial_form i.val a hipos (Nat.le_of_not_gt hlt)
      (h a ha i hipos (Nat.le_of_not_gt hlt))

theorem frozenSmall_of_rowFactorial
    (h : ∀ᶠ n : ℕ in atTop, RemainingRowFactorial n) :
    CustomSmall.FrozenSmallCoefficientBound := by
  apply SmallStep3.frozenSmall_of_remaining
  filter_upwards [h] with n hn
  exact remainingFiniteInputs_of_rowFactorial n hn

end
end KTheta.SmallStep4
