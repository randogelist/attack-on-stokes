import MinFacGP

/-! Static audit surface for the example-free analytical `Nat.minFac` GP. -/

#check MinFacGP.MINFAC_EQ_IFF_DIVISOR_GP_GROUND_STATE
#check MinFacGP.Analytic.feature_mul
#check MinFacGP.Analytic.kernel_eq_laplace
#check MinFacGP.Analytic.kernel_symm
#check MinFacGP.Analytic.variance_eq_sum_sq
#check MinFacGP.Analytic.variance_nonneg
#check MinFacGP.Analytic.variance_eq_laplace
#check MinFacGP.Analytic.variance_pos
#check MinFacGP.Analytic.normalizedVariance_eq_sum
#check MinFacGP.Analytic.normalizedVariance_pos
#check MinFacGP.Analytic.tendsto_normalizedTerm
#check MinFacGP.Analytic.normalizedVariance_tendsto_one
#check MinFacGP.Analytic.log_normalizedVariance_div_tendsto_zero
#check MinFacGP.Analytic.freeEnergy_eq_groundState_sub_log_normalized
#check MinFacGP.Analytic.freeEnergy_tendsto_minFac
#check MinFacGP.Analytic.FreeEnergyRecoversMinFac
#check MinFacGP.Analytic.NormalizedVarianceRecoversMinFac
#check MinFacGP.Analytic.AnalyticMinFacEncoding
#check MinFacGP.Analytic.ANALYTIC_MINFAC_ENCODING

#print axioms MinFacGP.MINFAC_EQ_IFF_DIVISOR_GP_GROUND_STATE
#print axioms MinFacGP.Analytic.feature_mul
#print axioms MinFacGP.Analytic.kernel_eq_laplace
#print axioms MinFacGP.Analytic.kernel_symm
#print axioms MinFacGP.Analytic.variance_eq_sum_sq
#print axioms MinFacGP.Analytic.variance_nonneg
#print axioms MinFacGP.Analytic.variance_eq_laplace
#print axioms MinFacGP.Analytic.variance_pos
#print axioms MinFacGP.Analytic.normalizedVariance_eq_sum
#print axioms MinFacGP.Analytic.normalizedVariance_pos
#print axioms MinFacGP.Analytic.tendsto_normalizedTerm
#print axioms MinFacGP.Analytic.normalizedVariance_tendsto_one
#print axioms MinFacGP.Analytic.log_normalizedVariance_div_tendsto_zero
#print axioms MinFacGP.Analytic.freeEnergy_eq_groundState_sub_log_normalized
#print axioms MinFacGP.Analytic.freeEnergy_tendsto_minFac
#print axioms MinFacGP.Analytic.ANALYTIC_MINFAC_ENCODING
