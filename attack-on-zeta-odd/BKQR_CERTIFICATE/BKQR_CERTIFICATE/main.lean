import BKQR_CERTIFICATE.Characterization
import BKQR_CERTIFICATE.Spine.Saturation
import BKQR_CERTIFICATE.Spine.Seed
import BKQR_CERTIFICATE.Spine.Compact

/-! The BKQRH route is independent of the earlier growth hypotheses. -/

namespace BKQ.Certificate
noncomputable section

/-- Main two-order result. The three auxiliary proofs are still required.
Every finite comparison in CofinalChecks uses rational arithmetic. -/
theorem bkqrh_certificate (hp : Strip.PrimeLimitEvaluation) (ha : Strip.AperyAtThree)
    (hd : Strip.DiskBounds) (cx : Strip.CX_BKQRH) :
    (Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re) ∧
      Strip.CofinalChecks :=
  ⟨Strip.zeta_five_seven_of_bkqrh hp ha hd cx, Strip.cofinal_of_bkqrh hp ha hd cx⟩

/-! Earlier fixed-cutoff alternatives. -/

theorem conditional_step (s : Order) (eta : EtaEnclosure s)
    (seed : h s 16 < 36864) (cx : Growth (h s)) : Irrational (theta s) :=
  irrational_of_not_saturates s eta (growth_excludes_saturation seed cx)

theorem conditional_dyadic (s : Order) (eta : EtaEnclosure s)
    (seed : h s 16 < 65536) (cx : Dyadic (h s)) : Irrational (theta s) :=
  irrational_of_not_saturates s eta (dyadic_excludes_saturation seed cx)

theorem zeta_seven_of_growth (eta : EtaEnclosure .seven)
    (replay : Replay16 .seven) (cx : Growth (h .seven)) :
    Irrational (riemannZeta 7).re :=
  conditional_step .seven eta (seed_of_replay .seven replay) cx

theorem zeta_five_of_growth (eta : EtaEnclosure .five)
    (replay : Replay16 .five) (cx : Growth (h .five)) :
    Irrational (riemannZeta 5).re :=
  conditional_step .five eta (seed_of_replay .five replay) cx

theorem zeta_seven_of_dyadic (eta : EtaEnclosure .seven)
    (replay : Replay16 .seven) (cx : Dyadic (h .seven)) :
    Irrational (riemannZeta 7).re :=
  conditional_dyadic .seven eta
    (lt_trans (seed_of_replay .seven replay) (by decide)) cx

theorem zeta_five_of_dyadic (eta : EtaEnclosure .five)
    (replay : Replay16 .five) (cx : Dyadic (h .five)) :
    Irrational (riemannZeta 5).re :=
  conditional_dyadic .five eta
    (lt_trans (seed_of_replay .five replay) (by decide)) cx

/-- Dyadic routes needing only the ten-prime checks as finite data. -/
theorem zeta_seven_of_ten (eta : EtaEnclosure .seven)
    (ten : TenCheck .seven) (cx : Dyadic (h .seven)) :
    Irrational (riemannZeta 7).re :=
  conditional_dyadic .seven eta (dyadic_seed_of_ten .seven ten) cx

theorem zeta_five_of_ten (eta : EtaEnclosure .five)
    (ten : TenCheck .five) (cx : Dyadic (h .five)) :
    Irrational (riemannZeta 5).re :=
  conditional_dyadic .five eta (dyadic_seed_of_ten .five ten) cx

/-- The common primality obligation and one scalar equality replace the
full replay of the prime rows for these two public dyadic statements. -/
theorem zeta_seven_compact (eta : EtaEnclosure .seven) (hp : PrimeTen)
    (scalar : ScalarReplay .seven) (cx : Dyadic (h .seven)) :
    Irrational (riemannZeta 7).re :=
  zeta_seven_of_ten eta (ten_of_scalar .seven hp scalar) cx

theorem zeta_five_compact (eta : EtaEnclosure .five) (hp : PrimeTen)
    (scalar : ScalarReplay .five) (cx : Dyadic (h .five)) :
    Irrational (riemannZeta 5).re :=
  zeta_five_of_ten eta (ten_of_scalar .five hp scalar) cx

end
end BKQ.Certificate
