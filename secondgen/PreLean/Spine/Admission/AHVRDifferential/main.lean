import AHVRPNT_DIFFERENTIAL_OZDI
import PreLean.Spine.Admission.AHVRDifferential.Spine.Channels

/-!
# E01–E06 and N01

The proof of N01 lives in AHVRPNT_DIFFERENTIAL_OZDI. These checks use the
original OZDI family. The two other representations below leave E04 unchanged.
-/

set_option autoImplicit false

open Filter Secondgen.Admission Secondgen.Admission.AHVRDifferential
open scoped Topology

namespace OZDI

example : OZDI.Statement ↔ CX_AHVRPNT_DIFFERENTIAL :=
  statement_iff_ahvrpnt_differential

example : CX_AHVRPNT_DIFFERENTIAL → OZDI.Statement :=
  of_ahvrpnt_differential

/-- The same cancellation criterion written in raised Euler derivatives. -/
theorem statement_iff_raised_euler :
    OZDI.Statement ↔
      ∀ (P : Poly) (a : Index), IsLead P.vars a → Relation P →
        liminf (fun N => ‖eulerRatio P a N‖) atTop = 0 := by
  rw [statement_iff_ahvrpnt_differential]
  simp only [CX_AHVRPNT_DIFFERENTIAL, eulerRatio_eq]

/-- Equivalently, on each relation its normalized GP row must tend to zero. -/
theorem statement_iff_normalized_gp :
    OZDI.Statement ↔
      ∀ (P : Poly) (a : Index), IsLead P.vars a → Relation P →
        Tendsto (fun n : ℕ => scale a ((n + 1 : ℕ) : ℝ) * beta P.vars P n)
          atTop (𝓝 0) := by
  rw [statement_iff_ahvrpnt_differential, differential_iff_leading]
  constructor
  · intro h P a ha hp
    have ht := beta_limit P a ha
    rw [h P a ha hp] at ht
    exact ht
  · intro h P a ha hp
    exact tendsto_nhds_unique (beta_limit P a ha) (h P a ha hp)

end OZDI

-- These requests produce diagnostics only when Lean elaborates this file.
#print axioms Secondgen.Admission.AHVRInputs.AX01
#print axioms Secondgen.Admission.AHVRInputs.AX02
#print axioms Secondgen.Admission.AHVRInputs.AX03
#print axioms Secondgen.Admission.AHVRInputs.AX04
#print axioms Secondgen.Admission.AHVRInputs.AX05
#print axioms Secondgen.Admission.AHVRInputs.AX06
#print axioms Secondgen.Admission.AHVRInputs.AX07
#print axioms Secondgen.Admission.AHVRInputs.AX08
#print axioms Secondgen.Admission.AHVRInputs.AX09
#print axioms Secondgen.Admission.AHVRInputs.AX10
#print axioms Secondgen.Admission.AHVRDifferential.exists_lead
#print axioms Secondgen.Admission.AHVRDifferential.denominator_ne_zero
#print axioms Secondgen.Admission.AHVRDifferential.moment_ratio_limit
#print axioms Secondgen.Admission.AHVRDifferential.ratio_zero_hasSum
#print axioms Secondgen.Admission.AHVRDifferential.eulerRatio_limit
#print axioms Secondgen.Admission.AHVRDifferential.ratio_liminf
#print axioms Secondgen.Admission.AHVRDifferential.differential_iff_leading
#print axioms Secondgen.Admission.AHVRDifferential.positive_liminf_of_dependence
#print axioms Secondgen.Admission.algebraicIndependent_iff_ahvr_differential
#print axioms OZDI.statement_iff_ahvrpnt_differential
#print axioms OZDI.of_ahvrpnt_differential
#print axioms OZDI.statement_iff_raised_euler
#print axioms OZDI.statement_iff_normalized_gp
