import MinFacGP

/-! Static audit surface for the example-free analytical `Nat.minFac` GP. -/

#check MinFacGP.MINFAC_EQ_IFF_DIVISOR_GP_GROUND_STATE
#check MinFacGP.Analytic.feature_mul
#check MinFacGP.Analytic.kernel_eq_laplace
#check MinFacGP.Analytic.kernel_symm
#check MinFacGP.Analytic.variance_eq_sum_sq
#check MinFacGP.Analytic.variance_nonneg
#check MinFacGP.Analytic.variance_eq_laplace
#check MinFacGP.Analytic.FreeEnergyRecoversMinFac
#check MinFacGP.Analytic.NormalizedVarianceRecoversMinFac
#check MinFacGP.Analytic.AnalyticMinFacEncoding

#print axioms MinFacGP.MINFAC_EQ_IFF_DIVISOR_GP_GROUND_STATE
#print axioms MinFacGP.Analytic.feature_mul
#print axioms MinFacGP.Analytic.kernel_eq_laplace
#print axioms MinFacGP.Analytic.kernel_symm
#print axioms MinFacGP.Analytic.variance_eq_sum_sq
#print axioms MinFacGP.Analytic.variance_nonneg
#print axioms MinFacGP.Analytic.variance_eq_laplace
