import CollatzDeltaOne.Monks.OneCX.main
import CollatzDeltaOne.PrimeTransfer.Main

/-! Optional comparisons with the project's density-one and finite pair
criteria. These comparisons are downstream of OneCX.main. -/
namespace CollatzDeltaOne.Monks.OneCX

set_option autoImplicit false

/-- The project also derives strict positivity from its central bound. -/
theorem positive_from_central : CX_pos :=
  CollatzDeltaOne.PrimeTransfer.density

theorem arith_iff_density_one :
    CX_arith ↔ CollatzDeltaOne.PrimeTransfer.DensityOne :=
  CollatzDeltaOne.Monks.OneCX.arith_iff_collatz.trans
    CollatzDeltaOne.PrimeTransfer.Component.ordinary_iff.symm

theorem arith_iff_certificates :
    CX_arith ↔ CollatzDeltaOne.PrimeTransfer.CofinalCertificates :=
  arith_iff_density_one.trans CollatzDeltaOne.PrimeTransfer.cofinal_criterion

/-- The two tests use exactly the same starting progression 3*i+2. -/
theorem arith_iff_pairs :
    CX_arith ↔ CollatzDeltaOne.PrimeTransfer.CofinalPairs 3 2 :=
  arith_iff_density_one.trans
    (CollatzDeltaOne.PrimeTransfer.fixed_progression 3 2 (by decide) (by decide))

end CollatzDeltaOne.Monks.OneCX

#print axioms CollatzDeltaOne.Monks.OneCX.positive_from_central
#print axioms CollatzDeltaOne.Monks.OneCX.arith_iff_density_one
#print axioms CollatzDeltaOne.Monks.OneCX.arith_iff_certificates
#print axioms CollatzDeltaOne.Monks.OneCX.arith_iff_pairs
