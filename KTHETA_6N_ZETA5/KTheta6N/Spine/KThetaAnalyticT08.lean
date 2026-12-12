import KTheta6N.Spine.KThetaAnalyticCore

namespace KTheta.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem tangent_8_pass : tangentCheck 8 = true :=
  (tangentCheck_eq_fast 8).trans (by decide +kernel)

end KTheta.Analytic
