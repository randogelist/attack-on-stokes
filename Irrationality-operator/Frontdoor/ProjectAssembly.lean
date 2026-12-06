import Frontdoor.Assembly
import Frontdoor.ResidualBridge
import Frontdoor.ConcreteAdmission
import Frontdoor.NativeTopology
import Frontdoor.NativeHausdorffLower

/-!
# FRONTDOOR assembly from native arithmetic, topology, and measure

All three concrete certificates now have proof bodies referring to the
actual construction. The general research inputs remain declared in their
historical interface module, but no proof below calls either axiom.

Legacy public signatures, including the former balance argument, are
retained for compatibility. The new primary endpoint frontdoor_native has
only b and the admission condition 2 <= b as explicit arguments.

This is prepared source. Native edge/bridge gates and the final theorem
axiom inspection must succeed before a native closure is reported.
-/

namespace NumberTheory.Frontdoor

theorem arithmeticCertificate_of_project_inputs (b : ℕ) (hb : 2 ≤ b) :
    ArithmeticCertificate b := by
  exact arithmeticCertificate_of_variable_tail b hb

theorem topologyCertificate_of_project_inputs (b : ℕ) (hb : 2 ≤ b) :
    TopologyCertificate b := by
  exact topologyCertificate_of_variable_tail b hb

theorem interiorMeasureCertificate_native (b : ℕ) (hb : 2 ≤ b) :
    InteriorMeasureCertificate b := by
  constructor
  intro s hs ht
  exact native_hausdorffMeasure_critical b hb s hs ht

/-- Compatibility adapter: the former balance premise is no longer needed
by the proof, because the actual critical measure is proved natively. -/
theorem interiorMeasureCertificate_of_project_inputs (b : ℕ) (hb : 2 ≤ b)
    (balance : ∀ s : ℝ, 0 < s → s < 1 →
      General.CriticalBalance (cubicSystem b s) s) :
    InteriorMeasureCertificate b := by
  exact interiorMeasureCertificate_native b hb

/-- The full fixed FRONTDOOR statement from the actual native certificates. -/
theorem frontdoor_native (b : ℕ) (hb : 2 ≤ b) : Statement b := by
  exact frontdoor_of_certificates b
    (arithmeticCertificate_of_variable_tail b hb)
    (topologyCertificate_of_variable_tail b hb)
    (interiorMeasureCertificate_native b hb)

/-- Retained legacy signature, now discharged through the native endpoint. -/
theorem frontdoor_of_project_inputs (b : ℕ) (hb : 2 ≤ b)
    (balance : ∀ s : ℝ, 0 < s → s < 1 →
      General.CriticalBalance (cubicSystem b s) s) : Statement b := by
  exact frontdoor_native b hb

end NumberTheory.Frontdoor
