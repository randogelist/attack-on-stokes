import QQRH_PartB.Spine.PrimePowers
import QQRH_PartB.Spine.GaussianDerivative
import QQRH_PartB.main
import QQRH_PartB.Spine.RawEndpoint
import QQRH_PartB.Spine.ZeroHeight
import QQRH_PartB.Spine.GaussianAbel
import QQRH_PartB.Spine.TermCertificate
import QQRH_PartB.Spine.Atan
import QQRH_PartB.Spine.Exp
import QQRH_PartB.Spine.Log

open QQRHPrimeRootArithmetic.PartB

#check partB_of_eventual
#print axioms partB_of_eventual
#print axioms partB_without_XiMass
#print axioms raw_abel
#print axioms theta_envelope
#print axioms termRounding_of_enclosures
#print axioms source_envelope
#print axioms gaussWeight_deriv_exp

example (G : PrimeGaussian) : QQRHPrimeRootArithmetic.CX_this score :=
  partB_without_XiMass termRounding G
