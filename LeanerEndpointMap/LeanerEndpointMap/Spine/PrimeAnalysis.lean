import LeanerEndpointMap.Spine.Audit
import AHVRPNTChecks.PriorityBase
import AHVRPNTChecks.PrimeHeatPrincipalBridge.main
import AHVRPNTChecks.GP4D.main
import AHVRPNTChecks.GPExceedance.main

set_option autoImplicit false
set_option pp.fullNames true

-- P01 · Continued reconstruction and convergence against compactly supported continuous tests for the conductor-one principal character.
#check @PriorityBase.AHVRPNT.principal_reconstruction
run_cmd LeanerEndpointMap.auditEndpoint "P01" ``PriorityBase.AHVRPNT.principal_reconstruction

-- P02 · PrincipalPair ↔ RiemannHypothesis.
#check @AHVR.PrimeReconstruction.HeatLink.PRINCIPAL_A21_A28_IFF_RH
run_cmd LeanerEndpointMap.auditEndpoint "P02" ``AHVR.PrimeReconstruction.HeatLink.PRINCIPAL_A21_A28_IFF_RH

-- P03 · For k ≥ 0 and Re s > 1, the conductor-one moment is an iterated four-dimensional Laplacian of the lifted negative logarithmic derivative.
#check @AHVR.PrimeReconstruction.GP4D.GP_4D_ZETA_MOMENT
run_cmd LeanerEndpointMap.auditEndpoint "P03" ``AHVR.PrimeReconstruction.GP4D.GP_4D_ZETA_MOMENT

-- P04 · The spatial exceedance statistic tends to the mass of the union of shadow intervals.
#check @AHVR.PrimeReconstruction.GPExceedance.GP_EXCEEDANCE_LIMIT
run_cmd LeanerEndpointMap.auditEndpoint "P04" ``AHVR.PrimeReconstruction.GPExceedance.GP_EXCEEDANCE_LIMIT

-- P05 · RH ↔ the exceedance statistic tends to zero.
#check @AHVR.PrimeReconstruction.GPExceedance.GP_EXCEEDANCE_RH_IFF
run_cmd LeanerEndpointMap.auditEndpoint "P05" ``AHVR.PrimeReconstruction.GPExceedance.GP_EXCEEDANCE_RH_IFF
