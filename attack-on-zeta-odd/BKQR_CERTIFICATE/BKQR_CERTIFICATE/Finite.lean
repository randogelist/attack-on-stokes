import BKQR_CERTIFICATE.main
import BKQR_CERTIFICATE.Spine.Scalar
import BKQR_CERTIFICATE.Spine.PrimeTen

/-! The integer identity is a finite outstanding obligation. The analytic
enclosure and the infinitely many dyadic bounds remain explicit. -/

namespace BKQ.Certificate
noncomputable section

theorem dyadic_seed_of_integer_sum (s : Order) (hs : sumReplay s) :
    h s 16 < 65536 :=
  dyadic_seed_of_ten s (ten_of_scalar s primeTen_verified (scalar_of_sumReplay s hs))

theorem zeta_seven_of_integer_sum (eta : EtaEnclosure .seven)
    (hs : sumReplay .seven) (cx : Dyadic (h .seven)) :
    Irrational (riemannZeta 7).re :=
  conditional_dyadic .seven eta (dyadic_seed_of_integer_sum .seven hs) cx

theorem zeta_five_of_integer_sum (eta : EtaEnclosure .five)
    (hs : sumReplay .five) (cx : Dyadic (h .five)) :
    Irrational (riemannZeta 5).re :=
  conditional_dyadic .five eta (dyadic_seed_of_integer_sum .five hs) cx

end
end BKQ.Certificate
