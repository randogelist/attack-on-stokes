import KTheta6N.Spine.KThetaAnalyticCore

namespace KTheta.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem tangent_7_pass : tangentCheck 7 = true :=
  (tangentCheck_eq_fast 7).trans (by decide +kernel)

end KTheta.Analytic
