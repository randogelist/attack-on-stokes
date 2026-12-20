import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Formula
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Zeros
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Boundary
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Chebotarev.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.Spine.Hecke

/-!
The split-prime root, the fourth-power estimate for the actual field
coefficients and the all-integer field mean are equivalent on the same
tower. The implication from literal GRH to the field estimate is separate.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open SplitPNT Infrastructure TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly

def FieldLevels (T : Tower) : Prop :=
  UnboundedLevels (fun j => FieldFourth (T.stage j).K (exponent j))

theorem O02_of_field_riesz {T : Tower} (h : FieldLevels T) : CX_PNT_SPLIT_FOURTH T := by
  intro J
  obtain ⟨j, hJ, hj, hjK⟩ := h J
  exact ⟨j, hJ, hj, fourth_of_fieldFourth (T.stage j).K (exponent_range hj).1 hjK⟩

theorem O02_iff_field_riesz (T : Tower) : CX_PNT_SPLIT_FOURTH T ↔ FieldLevels T := by
  refine ⟨?_, O02_of_field_riesz⟩
  intro h J
  obtain ⟨j, hJ, hj, hjK⟩ := h J
  exact ⟨j, hJ, hj, fieldFourth_of_fourth (T.stage j).K hjK⟩

theorem O02_iff_mean_levels (T : Tower) : CX_PNT_SPLIT_FOURTH T ↔ MeanLevels T := by
  refine ⟨fourth_levels, ?_⟩
  intro h J
  obtain ⟨j, hJ, hj, hm⟩ := h J
  exact ⟨j, hJ, hj, fourth_of_mean (T.stage j).K (exponent_range hj).1 hm⟩

/-- An open analytic implication. Constants may depend on the field and exponent. -/
def DedekindRieszLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    DedekindFieldRH K → ∀ a : ℝ, 1/2 < a → FieldFourth K a

theorem lower_iff_prefix :
    DedekindRieszLower ↔
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
        DedekindFieldRH K → WX06.Lower (fieldError K) := by
  constructor
  · intro h K fld nf gal rh
    apply (lower_iff_fourth K).mpr
    exact fun a ha => fourth_of_fieldFourth K ha (h K rh a ha)
  · intro h K fld nf gal rh a ha
    exact fieldFourth_of_fourth K ((lower_iff_fourth K).mp (h K rh) a ha)

theorem lower_of_effective (h : O02.EffectiveChebotarev) : DedekindRieszLower := by
  intro K fld nf gal rh a ha
  exact fieldFourth_of_fourth K
    (O02.fourth_of_count K ((O02.arithmetic_iff_count K).mp (h K rh)) ha)

theorem O02_of_grh_and_riesz (T : Tower) (bridge : DedekindRieszLower)
    (grh : GALOIS_DEDEKIND_RH) : CX_PNT_SPLIT_FOURTH T := by
  apply O02_of_field_riesz
  intro J
  let j := max J 3
  have hj : 3 ≤ j := le_max_right _ _
  exact ⟨j, le_max_left _ _, hj, bridge (T.stage j).K (grh _ (T.stage j).gal)
    _ (exponent_range hj).1⟩

theorem O02_iff_grh_via_riesz {T : Tower} (data : TowerBackground T)
    (ex : O02.GaloisContinuations) (bridge : DedekindRieszLower) :
    CX_PNT_SPLIT_FOURTH T ↔ GALOIS_DEDEKIND_RH :=
  ⟨O02.galois_grh_of_O02 data ex, O02_of_grh_and_riesz T bridge⟩

/-- Classical data, with no critical-line or prime-estimate hypothesis.
The same completion must work for both clauses. -/
def FormulaData (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : FieldCompletion K, F.object.OrderBound ∧ PairedFormula F

theorem fieldFourth_of_formula {K : Type} [Field K] [NumberField K]
    (data : FormulaData K) (grh : DedekindFieldRH K) {a : ℝ} (ha : 1/2 ≤ a) :
    FieldFourth K a := by
  obtain ⟨F, ho, hf⟩ := data
  exact fieldFourth_mono ha (square_root_field F ho (boundary_free F) hf grh)

theorem lower_of_formulas
    (data : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], FormulaData K) :
    DedekindRieszLower := by
  intro K fld nf gal rh a ha
  exact fieldFourth_of_formula (data K) rh ha.le

/-- A cofinal collection of formulas suffices. No analytic data required
on the other fields, and no use of O01 in this implication. -/
theorem O02_of_cofinal_formulas {T : Tower}
    (data : UnboundedLevels (fun j => FormulaData (T.stage j).K))
    (grh : GALOIS_DEDEKIND_RH) : CX_PNT_SPLIT_FOURTH T := by
  apply O02_of_field_riesz
  intro J
  obtain ⟨j, hJ, hj, hjK⟩ := data J
  exact ⟨j, hJ, hj, fieldFourth_of_formula hjK
    (grh (T.stage j).K (T.stage j).gal) (exponent_range hj).1.le⟩

/-- A second sufficient set of analytic tasks. Spectral continuity and the
spectral moment evaluations must hold for the same completion on each chosen
level. The derivative samples and reconstruction are internal steps. -/
def SampleData (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : FieldCompletion K, F.object.OrderBound ∧ MomentData F

theorem formulaData_of_samples {K : Type} [Field K] [NumberField K]
    (h : SampleData K) : FormulaData K := by
  obtain ⟨F, ho, hm⟩ := h
  exact ⟨F, ho, formula_of_moments F ho hm⟩

theorem O02_of_cofinal_samples {T : Tower}
    (data : UnboundedLevels (fun j => SampleData (T.stage j).K))
    (grh : GALOIS_DEDEKIND_RH) : CX_PNT_SPLIT_FOURTH T := by
  refine O02_of_cofinal_formulas ?_ grh
  intro J
  obtain ⟨j, hJ, hj, hjK⟩ := data J
  exact ⟨j, hJ, hj, formulaData_of_samples hjK⟩

/-- Use the same two-pole Hecke completion as O01. Division by 2π
cannot increase the norm or the order bound. -/
def HeckeGrowth {K : Type} [Field K] [NumberField K] (H : O01.HeckeData K) : Prop :=
  ∃ C θ : ℝ, 0 ≤ C ∧ 1 ≤ θ ∧ θ < 2 ∧
    ∀ s : ℂ, ‖H.value s‖ ≤ Real.exp (C * (1 + ‖s‖)^θ)

theorem order_of_hecke {K : Type} [Field K] [NumberField K] (H : O01.HeckeData K)
    (growth : HeckeGrowth H) : H.toField.object.OrderBound := by
  obtain ⟨C, θ, hC, hθ, ht, hg⟩ := growth
  refine ⟨C, θ, hC, hθ, ht, fun s => ?_⟩
  change ‖H.value s / 2 / (Real.pi : ℂ)‖ ≤ _
  rw [norm_div, norm_div, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le]
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  exact (div_le_self (by positivity) hp).trans
    ((div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans (hg s))

/-- The order bound and the spectral calculation are for the O01
completion itself. The latter can use the GRH conclusion about zeros. -/
theorem O02_of_cofinal_hecke {T : Tower}
    (models : UnboundedLevels (fun j => ∃ H : O01.HeckeData (T.stage j).K,
      HeckeGrowth H ∧ (DedekindFieldRH (T.stage j).K → MomentData H.toField)))
    (grh : GALOIS_DEDEKIND_RH) : CX_PNT_SPLIT_FOURTH T := by
  refine O02_of_cofinal_samples ?_ grh
  intro J
  obtain ⟨j, hJ, hj, H, growth, spectral⟩ := models J
  exact ⟨j, hJ, hj, H.toField, order_of_hecke H growth,
    spectral (grh (T.stage j).K (T.stage j).gal)⟩

/-- Only the finite part and each individual zero kernel have to be
integrated. The infinite series interchange follows from the mass at 3. -/
theorem O02_of_cofinal_kernels {T : Tower}
    (models : UnboundedLevels (fun j => ∃ H : O01.HeckeData (T.stage j).K,
      HeckeGrowth H ∧ (DedekindFieldRH (T.stage j).K → KernelMoments H.toField)))
    (grh : GALOIS_DEDEKIND_RH) : CX_PNT_SPLIT_FOURTH T := by
  refine O02_of_cofinal_hecke ?_ grh
  intro J
  obtain ⟨j, hJ, hj, H, growth, individual⟩ := models J
  exact ⟨j, hJ, hj, H, growth, fun rh =>
    moments_of_kernels H.toField (order_of_hecke H growth) rh (individual rh)⟩

theorem URH_of_field_riesz {T : Tower} (data : TowerBackground T)
    (cx : FieldLevels T)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02_of_field_riesz cx) g h f m

theorem URH_of_grh_and_riesz {T : Tower} (data : TowerBackground T)
    (bridge : DedekindRieszLower) (grh : GALOIS_DEDEKIND_RH)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02_of_grh_and_riesz T bridge grh) g h f m

theorem URH_of_cofinal_formulas {T : Tower} (data : TowerBackground T)
    (formulas : UnboundedLevels (fun j => FormulaData (T.stage j).K))
    (grh : GALOIS_DEDEKIND_RH)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02_of_cofinal_formulas formulas grh) g h f m

end Secondgen.Admission.OddURH.O02Riesz

end
