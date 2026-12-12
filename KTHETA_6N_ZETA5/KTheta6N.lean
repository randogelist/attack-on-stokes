import KTheta6N.main
import KTheta6N.Spine.RawWindow

namespace KTheta6N

/-- An additional implication with cofinal coefficient checks. The main
module retains the eventual bound and the fixed polynomial identity. -/
theorem irrational_of_cofinal_raw_and_cap
    (hgood : ∀ N : ℕ, ∃ n ≥ N, ¬ BadPrimeAt n)
    (hcap : RealEstimate.ElementaryCap) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  irrational_of_cofinal_raw
    (signedLimit_of_rates MiddleCell.concreteMiddle (rawRate_of_elementary_cap hcap))
    hgood

end KTheta6N

#print axioms KTheta6N.irrational_of_cofinal_raw_and_cap
