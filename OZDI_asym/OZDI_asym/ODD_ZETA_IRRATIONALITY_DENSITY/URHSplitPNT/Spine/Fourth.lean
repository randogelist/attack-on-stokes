import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Tower
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Quartic

/-! The integer fourth-power alternative uses no sharp-cutoff PNT. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SplitPNT

open Filter Infrastructure TheEndOfRH

theorem fourth_mean (K : Type) [Field K] [NumberField K]
    {a : ℝ} (ha : 1/2 < a) (h : FourthAt K a) : MeanLower (fieldError K) a := by
  obtain ⟨C, hC, hlow⟩ := interpolate ha (fieldWeight_upper K) h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlow] with N hN
  refine le_trans ?_ (riesz_bound K N)
  linarith only [hN]

theorem fourth_levels {T : Tower} (cx : CX_PNT_SPLIT_FOURTH T) : MeanLevels T := by
  intro J
  obtain ⟨j, hJ, hj, h⟩ := cx J
  exact ⟨j, hJ, hj, fourth_mean (T.stage j).K (exponent_range hj).1 h⟩

theorem all_fields_of_fourth (data : FieldBackground) {T : Tower}
    (cx : CX_PNT_SPLIT_FOURTH T) : ALL_FIELD_DEDEKIND_RH :=
  all_fields_of_means data (fourth_levels cx)

end Secondgen.Admission.OddURH.SplitPNT

end
