import BKQRH_OZDI.Phase.main
namespace BKQRH_OZDI.Accelerated
open scoped BigOperators
noncomputable def kernel (n a r : ℕ) (t : ℝ) : ℝ :=
  (n.factorial : ℝ) ^ (a - 2*r) *
    (∏ j ∈ Finset.Icc 1 (r*n), (t-j)*(t+n+j)) /
    (∏ j ∈ Finset.range (n+1), (t+j)^a)
noncomputable def linearForm (n a r : ℕ) : ℝ :=
  ∑' t : ℕ, kernel n a r (t+1)
-- Pending: reflection, partial fractions, parity, denominator control,
-- positivity and summability. Do not treat definitions as proofs.
end BKQRH_OZDI.Accelerated
