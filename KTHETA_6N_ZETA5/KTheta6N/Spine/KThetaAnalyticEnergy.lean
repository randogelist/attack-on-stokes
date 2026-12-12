import KTheta6N.Spine.KThetaAnalyticCore

namespace KTheta.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem energy_pass : energyCheck = true :=
  (energyCheck_eq_fast).trans (by decide +kernel)

end KTheta.Analytic
