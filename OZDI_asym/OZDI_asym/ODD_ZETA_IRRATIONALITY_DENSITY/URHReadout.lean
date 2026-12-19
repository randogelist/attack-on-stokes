import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCanonical
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHDivisor
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCutoff
import LanglandsAssembly.PLSIAHVRPNTExhaustion

/-! Connect the existing global Poisson–Lelong adapter and resolvent
decompositions to the moving-anchor result, without an extra zero hypothesis. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic

variable {ι : Type} {Z : ι → ℂ → Prop}

def divisorOfPLSI (G : GlobalPLSIAdapter Z) (i : ι) : CenteredDivisor (Z i) where
  F := (G.data i).F
  divisor := (G.data i).divisor
  multiplicity := (G.data i).multiplicity
  atom_multiplicity := (G.analytic i).atom_multiplicity
  multiplicity_exact := (G.analytic i).multiplicity_exact
  offzero_null := (G.analytic i).offzero_null
  reflected_zero := (G.analytic i).reflected_zero
  zero_readout := G.zero_readout i
  no_extra_zeros := G.no_extra_zeros i

def movingReadout (G : GlobalPLSIAdapter Z) (i : ι) {B : ℕ → ℝ}
    (hg : Tendsto B atTop atTop)
    (dec : ∀ j, ResolventDecomposition (G.data i) (B j)) :
    AxisReadout (Z i) B (fun j => fullResolvent (G.data i) (B j))
      (fun j => criticalResolvent (G.data i) (B j)) :=
  (divisorOfPLSI G i).readout hg (fun j => (dec j).off_axis_integrable)
    (fun j => (dec j).hadamard)

/-- These anchors correspond to the ordinary arguments 3, 5, 7, ... -/
def oddAnchor (j : ℕ) : ℝ := 5/2 + 2 * (j:ℝ)

theorem oddAnchor_grows : Tendsto oddAnchor atTop atTop := by
  refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro j
  unfold oddAnchor
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem plsi_iff_odd_cutoffs (G : GlobalPLSIAdapter Z) (i : ι)
    (dec : ∀ j, ResolventDecomposition (G.data i) (oddAnchor j))
    (T : ℕ → ℕ → ℝ)
    (ht : ∀ j, Tendsto (T j) atTop (nhds (criticalResolvent (G.data i) (oddAnchor j)))) :
    (∀ s, Z i s → s.re = (1:ℝ)/2) ↔
      ∃ᶠ j in atTop, ∃ᶠ N in atTop,
        oddAnchor j * (fullResolvent (G.data i) (oddAnchor j) - T j N) ≤ 1 :=
  (movingReadout G i oddAnchor_grows dec).iff_cutoffs T ht

#print axioms literal_dirichlet_line
#print axioms canonical_iff_grand_motivic
#print axioms selected_iff_grand_motivic
#print axioms literal_degree_one
#print axioms divisorOfPLSI
#print axioms movingReadout
#print axioms plsi_iff_odd_cutoffs

end Secondgen.Admission.OddURH

end
