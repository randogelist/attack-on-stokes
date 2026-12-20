import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandXi
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrincipalSpine

/-!
# Comparing the two principal statistics

This separate target uses the existing principal moment reconstruction
and response limit. The xi readout in the preceding target uses neither
result. The comparison here specifies exactly what an ordered match
between these particular statistics would entail.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

namespace Xi

open OverflowResidueRH TheEndOfRH TheEndOfRH.RHAxioms

theorem slope_eq_principal : object.slope = principalReading := by
  have he : AHVR.Character.completion (1 : DirichletCharacter ℂ 1) = entireRiemannXi := by
    funext z
    simp [AHVR.Character.completion]
  funext j
  have hs : Completed.samplePoint j =
      ((ahvrArgument (ahvrSampleShift 0) (j,0) : ℝ) : ℂ) := by
    norm_num [Completed.samplePoint, ahvrArgument, ahvrSampleShift]
    ring
  have hv : object.value = entireRiemannXi := rfl
  rw [← object.full_eq]
  change (deriv object.centered (oddAnchor j : ℂ) / object.centered (oddAnchor j : ℂ)).re = _
  rw [object.centered_slope, Completed.samplePoint_eq, hs, principalReading,
    AHVR.characterResponse, he, hv]

theorem moment_reads : Reads principalMomentPNT.primeStatistic object.slope := by
  rw [slope_eq_principal]
  exact fun j => ⟨fun N => principalMomentPNT.zeroStatistic (oddTest j N),
    principal_limit j, principal_response_limit j⟩

theorem moment_match_iff :
    OrderedMatch principalMomentPNT.primeStatistic object.data.stat ↔ RiemannHypothesis :=
  match_full_iff moment_reads

/-- This transfer uses the polynomial statistic. Its only identification
is a two-way match of the actual zero predicates at the given index. -/
def at_index (g : selectedFamilies.grand.Datum)
    (marks : ∀ s, selectedFamilies.grand.nontrivialZero g s ↔ IsMathlibNontrivialZetaZero s) :
    AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) object.slope
      (arithmetic object.data.stat) := by
  have he : selectedFamilies.grand.nontrivialZero g = IsMathlibNontrivialZetaZero :=
    funext (fun s => propext (marks s))
  rw [he]
  exact readout

end Xi

#print axioms Xi.slope_eq_principal
#print axioms Xi.moment_reads
#print axioms Xi.moment_match_iff
#print axioms Xi.at_index

end Secondgen.Admission.OddURH.GrandReadout

end
