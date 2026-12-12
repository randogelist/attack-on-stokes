import KTheta6N.main
import KTheta6N.Spine.ReducedWindow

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

/-- Only the open prime interval (3n,7n) remains in this premise. -/
theorem irrational_of_below_seven_and_cap
    (hgood : ∀ N : ℕ, ∃ n ≥ N, ¬ BadBelowSeven n)
    (hcap : RealEstimate.ElementaryCap) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  irrational_of_cofinal_raw_and_cap (cofinal_raw_of_below_seven hgood) hcap

end KTheta6N

#print axioms KTheta6N.irrational_of_cofinal_raw_and_cap
#print axioms KTheta6N.irrational_of_below_seven_and_cap
