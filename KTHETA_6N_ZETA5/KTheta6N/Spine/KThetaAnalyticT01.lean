import KTheta6N.Spine.KThetaAnalyticCore

namespace KTheta.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem tangent_1_pass : tangentCheck 1 = true :=
  (tangentCheck_eq_fast 1).trans (by decide +kernel)

end KTheta.Analytic
