import KTheta6N.Spine.KThetaAnalyticCore

namespace KTheta.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem tangent_10_pass : tangentCheck 10 = true :=
  (tangentCheck_eq_fast 10).trans (by decide +kernel)

end KTheta.Analytic
