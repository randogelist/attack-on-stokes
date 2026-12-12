import KTheta6N.Spine.KThetaAnalyticCore

namespace KTheta.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem constants_pass : constantsCheck = true := by decide +kernel

end KTheta.Analytic
