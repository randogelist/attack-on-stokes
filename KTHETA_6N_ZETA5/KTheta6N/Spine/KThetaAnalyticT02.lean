import KTheta6N.Spine.KThetaAnalyticCore

namespace KTheta.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem tangent_2_pass : tangentCheck 2 = true :=
  (tangentCheck_eq_fast 2).trans (by decide +kernel)

end KTheta.Analytic
