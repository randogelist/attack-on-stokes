import MinFacGPKernel

/-! Static audit surface for the universal divisor GP covariance kernel. -/

#check MinFacGP.Analytic.DivisorIndex
#check MinFacGP.Analytic.featureVector
#check MinFacGP.Analytic.kernel_eq_inner_featureVector
#check MinFacGP.Analytic.kernelMatrix
#check MinFacGP.Analytic.kernelMatrix_eq_gram
#check MinFacGP.Analytic.kernelMatrix_posSemidef
#check MinFacGP.Analytic.IsPositiveSemidefiniteKernel
#check MinFacGP.Analytic.kernel_isPositiveSemidefinite
#check MinFacGP.Analytic.IsCovarianceKernel
#check MinFacGP.Analytic.DIVISOR_GP_COVARIANCE_KERNEL

#print axioms MinFacGP.Analytic.kernel_eq_inner_featureVector
#print axioms MinFacGP.Analytic.kernelMatrix_eq_gram
#print axioms MinFacGP.Analytic.kernelMatrix_posSemidef
#print axioms MinFacGP.Analytic.kernel_isPositiveSemidefinite
#print axioms MinFacGP.Analytic.DIVISOR_GP_COVARIANCE_KERNEL
