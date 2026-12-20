import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Base
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.FirstJet
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Constants
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.TrialFour
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Recurrence
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Height
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Separated

/-!
# Cofinal rational certificates for the principal bridge

The finite certificates through order four, the base energy, and the
arithmetic window statements below have no conjectural parameters.
The two routes to all orders display their remaining hypotheses.
-/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Cofinal OverflowResidueRH

theorem PRINCIPAL_BASE_ENERGY :
    HasSum (fun n => ‖baseCoeff n‖^2)
      (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) :=
  exact_base_energy

theorem PRINCIPAL_CERTIFICATE_AT_IFF (K : ℕ) :
    CertificateAt K ↔ hardyDefect < 1 / ((K+1 : ℕ) : ℝ) :=
  at_iff K

theorem PRINCIPAL_TWO_TERM_BOUND : hardyDefect < 3064 / 15625 :=
  (defect_trial_four exact_base_energy Real.eulerMascheroniConstant baseCoeff_one).trans_lt
    trial_four_margin

theorem PRINCIPAL_DEFECT_LT_FIFTH : hardyDefect < 1 / 5 :=
  PRINCIPAL_TWO_TERM_BOUND.trans (by norm_num)

theorem PRINCIPAL_CERTIFICATES_THROUGH_FOUR (K : ℕ) (hK : K ≤ 4) :
    CertificateAt K := by
  apply certificateAt_antitone hK
  apply (at_iff 4).mpr
  rw [show tolerance 4 = 1 / 5 by norm_num [tolerance]]
  exact PRINCIPAL_DEFECT_LT_FIFTH

theorem PRINCIPAL_COFINAL_IFF_ZERO : CofinalCertificates ↔ hardyDefect = 0 :=
  cofinal_iff_zero

theorem PRINCIPAL_COFINAL_IFF_PREFIXES : CofinalCertificates ↔ SmallPrefixes :=
  cofinal_iff_prefixes

theorem PRINCIPAL_WINDOW (k : ℕ) (hk : 2 ≤ k) :
    0 ≤ energy k ∧ 0 ≤ diagonal k ∧ diagonal k ≤ 1/4 - 1/(4*(k : ℚ)) ∧
    energy k = diagonal k + ∑ i ∈ Finset.range (k^3),
      ∑ j ∈ (Finset.range (k^3)).erase i,
        windowPair (k^3) (k^4) (coord (k^3) i) (coord (k^3) j) := by
  refine ⟨energy_nonneg k, diagonal_nonneg k, diagonal_le hk, ?_⟩
  rw [← cross_eq_pairs, cross]
  ring

theorem PRINCIPAL_SPARSE_IFF : SparseBound ↔ SmallWindows :=
  sparse_iff_smallWindows

theorem PRINCIPAL_RIGHT_OF_SPARSE (hl : WindowLower) (h : SparseBound) :
    ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s ≠ 0 :=
  right_of_sparse hl h

theorem PRINCIPAL_COFINAL_OF_SPARSE
    (hl : WindowLower) (hd : DefectSplit) (h : SparseBound) : CofinalCertificates :=
  certificates_of_sparse exact_base_energy hl hd h

theorem PRINCIPAL_COFINAL_OF_BOUNDED
    (hav : ∀ k, Separated k → AverageBound (cutoffMass (windowMass k)))
    {B : ℚ} (h : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ cross n ≤ B) : CofinalCertificates :=
  certificates_of_bounded exact_base_energy hav h

#print axioms mono_gram
#print axioms poly_isometry
#print axioms fractInv_energy
#print axioms exists_polyApprox
#print axioms fract_mellin
#print axioms poly_mellin
#print axioms profile_real
#print axioms profile_limit
#print axioms baseEnergy_of_real_limits
#print axioms PRINCIPAL_BASE_ENERGY
#print axioms baseCoeff_one
#print axioms PRINCIPAL_CERTIFICATE_AT_IFF
#print axioms PRINCIPAL_TWO_TERM_BOUND
#print axioms PRINCIPAL_DEFECT_LT_FIFTH
#print axioms PRINCIPAL_CERTIFICATES_THROUGH_FOUR
#print axioms six_of_enclosures
#print axioms certificateAt_le_forty_two
#print axioms PRINCIPAL_COFINAL_IFF_ZERO
#print axioms PRINCIPAL_COFINAL_IFF_PREFIXES
#print axioms floor_sum
#print axioms mass_cancel
#print axioms floorResidual_zero
#print axioms meanValue_zero
#print axioms meanValue_step
#print axioms meanValue_sum
#print axioms coord_sq_sum_sharp
#print axioms PRINCIPAL_WINDOW
#print axioms PRINCIPAL_SPARSE_IFF
#print axioms sparse_of_nonpos
#print axioms heightTest_of_sparse
#print axioms lowZeros_of_test
#print axioms heightCost_lt
#print axioms certificateAt_of_test
#print axioms PRINCIPAL_RIGHT_OF_SPARSE
#print axioms PRINCIPAL_COFINAL_OF_SPARSE
#print axioms average_sq_le
#print axioms average_bound
#print axioms certificates_of_average
#print axioms separated_of_bounded
#print axioms unboundedMass_of_bounded
#print axioms PRINCIPAL_COFINAL_OF_BOUNDED

end PrimeRadialHeatIsometry.PrincipalBridge
