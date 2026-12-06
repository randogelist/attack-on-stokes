import Frontdoor.Assembly
import Frontdoor.AnchorBridge
import Frontdoor.ResidualBridge

/-!
# FRONTDOOR spine with the two authorized project inputs

The concrete arithmetic and topology certificates are assembled here. The
remaining parameter-dependent scale balance is an explicit hypothesis, not
an additional axiom and not a restatement of the final FRONTDOOR conclusion.

The final theorem depends on exactly the two research inputs declared in
`Frontdoor.ProjectInputs`, in addition to the ordinary foundational axioms.
Its quantitative balance still needs a proof for the fixed construction.

Static source candidate; native work checks, final certification, and
database admission are separate evidence gates.
-/

namespace NumberTheory.Frontdoor

theorem arithmeticCertificate_of_project_inputs (b : ℕ) (hb : 2 ≤ b) :
    ArithmeticCertificate b := by
  refine {
    alphabet_two := ?_
    alphabet_mono := ?_
    alphabet_zero := fun j => alphabet_zero_of_cutoff b j (cubic_cutoff b hb j)
    alphabet_one := fun j => alphabet_one_of_cutoff b j (cubic_cutoff b hb j)
    anchor_value := anchor_value b hb
    localized := localized_of_project_core b hb
    residual := residual_of_project_core b hb
  }
  · intro s hs ht j
    exact alphabet_two_of_admitted (cubicSystem_admitted b hb s hs ht) j
  · intro s t hs hst _ j
    exact alphabet_mono_parameter b s t j hs hst (cubic_cutoff b hb j)

theorem topologyCertificate_of_project_inputs (b : ℕ) (hb : 2 ≤ b) :
    TopologyCertificate b := by
  constructor
  · intro s hs ht
    have core := General.AX_GENERAL_WITNESSED_FRONTIER_CORE
      (cubicSystem b s) (cubicSystem_admitted b hb s hs ht)
    simpa only [cubicSystem_family] using core.compact
  · intro s hs ht
    have core := General.AX_GENERAL_WITNESSED_FRONTIER_CORE
      (cubicSystem b s) (cubicSystem_admitted b hb s hs ht)
    simpa only [cubicSystem_family] using core.perfect

theorem interiorMeasureCertificate_of_project_inputs (b : ℕ) (hb : 2 ≤ b)
    (balance : ∀ s : ℝ, 0 < s → s < 1 →
      General.CriticalBalance (cubicSystem b s) s) :
    InteriorMeasureCertificate b := by
  constructor
  intro s hs ht
  have hmeasure := General.AX_FRONTIER_CRITICAL_MEASURE
    (cubicSystem b s) (cubicSystem_admitted b hb s hs.le ht.le)
    s hs ht (balance s hs ht)
  simpa only [cubicSystem_family] using hmeasure

/-- Full FRONTDOOR conclusion, conditional on the concrete scale balance and
the two declared generic project inputs. No unconditional closure is claimed. -/
theorem frontdoor_of_project_inputs (b : ℕ) (hb : 2 ≤ b)
    (balance : ∀ s : ℝ, 0 < s → s < 1 →
      General.CriticalBalance (cubicSystem b s) s) : Statement b := by
  exact frontdoor_of_certificates b
    (arithmeticCertificate_of_project_inputs b hb)
    (topologyCertificate_of_project_inputs b hb)
    (interiorMeasureCertificate_of_project_inputs b hb balance)

end NumberTheory.Frontdoor
