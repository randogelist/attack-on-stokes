import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.FirstCertificate
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.CoeffRows
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Arithmetic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Disk

/-! Prime heat and the principal Riesz criterion. The two arithmetic
roots and the Gram realization below have separate, visible hypotheses. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open OverflowResidueRH Filter
open scoped Topology

theorem PRIME_HEAT_RIESZ (n : ℕ) :
    heatMean n = Real.log
      (Secondgen.Admission.OddURH.PrincipalFourth.primeProduct n : ℝ) / (n:ℝ) :=
  heat_product n

theorem PRIME_HEAT_FOURTH_IFF :
    HeatFourth ↔ Secondgen.Admission.OddURH.PrincipalFourth.CX_PNT_Q_FOURTH :=
  heatFourth_iff

theorem PRINCIPAL_RIGHT_OF_HEAT (h : HeatFourth) :
    ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s ≠ 0 :=
  fun _ hs => right_of_heatFourth h hs

theorem PRINCIPAL_RIGHT_OF_HEAT_AT {a : ℝ} (ha : 1/2 < a) (ha' : a < 1)
    (h : HeatAt a) : ∀ s : ℂ, a < s.re → entireRiemannXi s ≠ 0 :=
  fun _ hs => xi_nonzero_of_heatAt ha ha' h hs

theorem PRINCIPAL_RIGHT_OF_PREFIXES (h : SmallPrefixes) :
    ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s ≠ 0 :=
  fun _ hs => right_of_smallPrefixes h hs

theorem PRINCIPAL_RIGHT_OF_TRIALS {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (h : Realizes H) (hs : SmallTrials) :
    ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s ≠ 0 :=
  fun _ hs' => right_of_smallHardy (hardy_of_smallTrials h hs) hs'

theorem PRINCIPAL_RIGHT_OF_GRAMS {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (h : Realizes H) (hlim : Tendsto defect atTop (𝓝 0)) :
    ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s ≠ 0 :=
  fun _ hs => right_of_smallHardy (hardy_of_smallGrams h (smallGrams_of_limit hlim)) hs

theorem PRINCIPAL_PREFIX_IFF_HARDY :
    SmallPrefixes ↔ SmallHardy := smallPrefixes_iff_smallHardy

theorem PRINCIPAL_GRAM_LIMIT {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (h : Realizes H) : Tendsto defect atTop (𝓝 hardyDefect) :=
  tendsto_defect h

theorem PRINCIPAL_GRAM_CRITERIA {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (h : Realizes H) :
    (SmallPrefixes ↔ SmallTrials) ∧ (SmallTrials ↔ SmallGrams) ∧
      (SmallGrams ↔ Tendsto defect atTop (𝓝 0)) :=
  ⟨smallPrefixes_iff_trials h, smallTrials_iff_smallGrams h, smallGrams_iff_limit h⟩

/-- The only premise is the cofinal family of finite rational trials. -/
theorem PRINCIPAL_RIGHT_OF_CERTIFICATES (h : CofinalCertificates) :
    ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s ≠ 0 :=
  PRINCIPAL_RIGHT_OF_PREFIXES h.prefixes

theorem PRINCIPAL_CERTIFICATE_IFF :
    CofinalCertificates ↔
      HasSum (fun n => ‖baseCoeff n‖^2)
        (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) ∧ hardyDefect = 0 :=
  certificates_iff

theorem PRINCIPAL_COEFFICIENT_ROWS (h : LaguerreData) : Realizes CoeffSpace :=
  realizes_of_laguerre h

theorem PRINCIPAL_CERTIFICATE_IFF_GRAMS (h : LaguerreData) :
    CofinalCertificates ↔ Tendsto defect atTop (𝓝 0) :=
  (certificates_iff_prefixes h.energy).trans
    (smallPrefixes_iff_limit (realizes_of_laguerre h))

#print axioms measured
#print axioms measured_energy
#print axioms transfer_exact
#print axioms PRIME_HEAT_RIESZ
#print axioms PRIME_HEAT_FOURTH_IFF
#print axioms xi_nonzero_of_heatAt
#print axioms principal_disk
#print axioms rh_of_heatFourth
#print axioms PRINCIPAL_RIGHT_OF_HEAT
#print axioms PRINCIPAL_RIGHT_OF_HEAT_AT
#print axioms half_plane_energy
#print axioms gram_optimizer
#print axioms gram_complex_optimizer
#print axioms row_residual_penalty
#print axioms Rows.optimal
#print axioms smallTrials_iff_smallGrams
#print axioms PRINCIPAL_RIGHT_OF_TRIALS
#print axioms disk_of_gram
#print axioms disk_of_bound
#print axioms error_hasSum
#print axioms prefix_obstruction
#print axioms PRINCIPAL_RIGHT_OF_PREFIXES
#print axioms PRINCIPAL_RIGHT_OF_GRAMS
#print axioms coeff_unique
#print axioms residual_iff_energy
#print axioms prefixBound_iff_residual
#print axioms PRINCIPAL_PREFIX_IFF_HARDY
#print axioms smallPrefixes_iff_defect_zero
#print axioms hardyDefect_obstruction
#print axioms trialValue_one_quarter
#print axioms defect_one
#print axioms gramOptimizer_one
#print axioms Rows.defect_floor
#print axioms Rows.trial_bounds
#print axioms Rows.corrected_upper
#print axioms corrected_lt
#print axioms trial_transfer_34
#print axioms defect_transfer_34
#print axioms PRINCIPAL_GRAM_LIMIT
#print axioms PRINCIPAL_GRAM_CRITERIA
#print axioms baseCoeff_zero
#print axioms errorCoeff_formula
#print axioms prefix_tail_le_shifted
#print axioms prefix_tail_le
#print axioms finiteCost_lt_iff
#print axioms finiteCost_floor
#print axioms bounded_costs_iff
#print axioms scalar_integral
#print axioms scalar_constant_limit
#print axioms scalar_lag_tail
#print axioms upperMass_tendsto
#print axioms movingCost_lt_iff
#print axioms exists_rat_trial
#print axioms first_movingCost
#print axioms certificate_zero
#print axioms CofinalCertificates.bound
#print axioms PRINCIPAL_CERTIFICATE_IFF
#print axioms PRINCIPAL_RIGHT_OF_CERTIFICATES
#print axioms coeff_gram
#print axioms shift_inner_hasSum
#print axioms firstCut_iff_energy
#print axioms rows_of_parseval
#print axioms PRINCIPAL_COEFFICIENT_ROWS
#print axioms PRINCIPAL_CERTIFICATE_IFF_GRAMS

end PrimeRadialHeatIsometry.PrincipalBridge

end
