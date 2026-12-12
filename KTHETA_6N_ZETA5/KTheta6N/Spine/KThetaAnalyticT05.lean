import KTheta6N.Spine.KThetaAnalyticCore

namespace KTheta.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem tangent_5_pass : tangentCheck 5 = true :=
  (tangentCheck_eq_fast 5).trans (by decide +kernel)

end KTheta.Analytic
