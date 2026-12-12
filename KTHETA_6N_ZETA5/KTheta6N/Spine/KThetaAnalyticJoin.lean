import KTheta6N.Spine.KThetaAnalyticConstants
import KTheta6N.Spine.KThetaAnalyticT00
import KTheta6N.Spine.KThetaAnalyticT01
import KTheta6N.Spine.KThetaAnalyticT02
import KTheta6N.Spine.KThetaAnalyticT03
import KTheta6N.Spine.KThetaAnalyticT04
import KTheta6N.Spine.KThetaAnalyticT05
import KTheta6N.Spine.KThetaAnalyticT06
import KTheta6N.Spine.KThetaAnalyticT07
import KTheta6N.Spine.KThetaAnalyticT08
import KTheta6N.Spine.KThetaAnalyticT09
import KTheta6N.Spine.KThetaAnalyticT10
import KTheta6N.Spine.KThetaAnalyticEnergy

namespace KTheta.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem check_pass : check = true := by
  simp only [check, constants_pass, tangent_0_pass, tangent_1_pass, tangent_2_pass,
    tangent_3_pass, tangent_4_pass, tangent_5_pass, tangent_6_pass, tangent_7_pass,
    tangent_8_pass, tangent_9_pass, tangent_10_pass, energy_pass, Bool.true_and]

private theorem leftOfAnd {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> simp_all

theorem gate_of_diagnostic (i : Nat) (h : tangentCheck i = true) :
    tangentGateAt weights points i = true :=
  leftOfAnd (a := tangentGateAt weights points i) (b := tangentDiagnostic i) h

theorem frozen_energy_gate : energyGateAt weights = true :=
  leftOfAnd (a := energyGateAt weights) (b := energyDiagnostic) energy_pass

theorem shape_frozen : shapeAt weights points = true := by decide +kernel

theorem checkAt_frozen : checkAt weights points = true := by
  simp only [checkAt, shape_frozen, constants_pass,
    gate_of_diagnostic 0 tangent_0_pass,
    gate_of_diagnostic 1 tangent_1_pass,
    gate_of_diagnostic 2 tangent_2_pass,
    gate_of_diagnostic 3 tangent_3_pass,
    gate_of_diagnostic 4 tangent_4_pass,
    gate_of_diagnostic 5 tangent_5_pass,
    gate_of_diagnostic 6 tangent_6_pass,
    gate_of_diagnostic 7 tangent_7_pass,
    gate_of_diagnostic 8 tangent_8_pass,
    gate_of_diagnostic 9 tangent_9_pass,
    gate_of_diagnostic 10 tangent_10_pass,
    frozen_energy_gate, Bool.true_and]

end KTheta.Analytic
