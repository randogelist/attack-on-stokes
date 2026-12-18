import FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentAdapter

/-! Prefix 01: canonical moment-adapter declarations only. -/

open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment

#check PrincipalAHVRMomentData
#check canonicalPrincipalMomentData
#check pGradientDirichletCoeff
#check pGradientVonMangoldtTransform
#check PGradientMomentReconstruction
#check RelationImpliesMomentAnnihilation

#print axioms transform_zero_of_relation_moment_admission
