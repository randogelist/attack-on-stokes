import EmporerAllDimensions.Spine.BX01
import EmporerAllDimensions.Spine.BX03
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-! The cell transform in (2). The chart takes values in a product of Ioc
intervals. Its pushforward is the restriction to the Ico cube, since the two
choices differ only on null faces. Positive analysis phase requires the
Fourier coefficient at -n. All equalities of L² functions are a.e. -/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.MixedParseval

open MeasureTheory UnitAddTorus
open scoped BigOperators ENNReal lp

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {b : ℕ}

abbrev Tor (b : ℕ) := UnitAddTorus (Fin b)
abbrev TorL2 (b : ℕ) := Lp ℂ 2 (volume : Measure (Tor b))

def lo (b : ℕ) : Residual b := fun _ => -(1 / 2 : ℝ)
def box (b : ℕ) : Set (Residual b) :=
  {x | ∀ j, x j ∈ Set.Ioc (lo b j) (lo b j + 1)}

theorem box_measurable (b : ℕ) : MeasurableSet (box b) :=
  MeasurableSet.univ_pi' (fun i : Fin b => measurableSet_Ioc (a := lo b i) (b := lo b i + 1))

theorem box_ae_cube (b : ℕ) : box b =ᵐ[volume] cube b := by
  let hi : Residual b := fun _ => 1 / 2
  have hb : box b = Set.univ.pi (fun i => Set.Ioc (lo b i) (hi i)) := by
    have htop (i : Fin b) : lo b i + 1 = hi i := by norm_num [lo, hi]
    ext x
    simp only [box, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, htop]
  have hc : cube b = Set.univ.pi (fun i => Set.Ico (lo b i) (hi i)) := by
    ext x
    simp [cube, lo, hi, Set.mem_pi, Set.mem_Ico]
  rw [hb, hc]
  exact (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin b => (volume : Measure ℝ))
    (f := lo b) (g := hi)).trans
    (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin b => (volume : Measure ℝ))
      (f := lo b) (g := hi)).symm

def cut (b : ℕ) : Tor b → Residual b :=
  Subtype.val ∘ measurableEquivPiIoc (lo b)

theorem cut_embedding (b : ℕ) : MeasurableEmbedding (cut b) :=
  (MeasurableEmbedding.subtype_coe (box_measurable b)).comp
    (measurableEquivPiIoc (lo b)).measurableEmbedding

theorem cut_preserving (b : ℕ) :
    MeasurePreserving (cut b) volume (volume.restrict (cube b)) := by
  rw [← Measure.restrict_congr_set (box_ae_cube b)]
  exact (measurePreserving_subtype_coe (box_measurable b)).comp
    (measurePreserving_equivPiIoc (lo b))

theorem torus_cut (z : Tor b) : BX03.torusPoint (cut b z) = z :=
  (measurableEquivPiIoc (lo b)).symm_apply_apply z

theorem torus_preserving (b : ℕ) :
    MeasurePreserving (BX03.torusPoint (d := b)) (volume.restrict (cube b)) volume := by
  have hm : Measurable (BX03.torusPoint (d := b)) :=
    measurable_pi_lambda _ fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  have he : BX03.torusPoint ∘ cut b = id := funext torus_cut
  rw [← (cut_preserving b).map_eq, Measure.map_map hm (cut_preserving b).measurable,
    he, Measure.map_id]

theorem cut_torus_ae (b : ℕ) :
    ∀ᵐ x ∂volume.restrict (cube b), cut b (BX03.torusPoint x) = x := by
  rw [← Measure.restrict_congr_set (box_ae_cube b)]
  filter_upwards [ae_restrict_mem (μ := volume) (box_measurable b)] with x hx
  exact congrArg Subtype.val ((measurableEquivPiIoc (lo b)).apply_symm_apply ⟨x, hx⟩)

theorem character_phase (n : Lattice b) (t : Residual b) :
    mFourier n (BX03.torusPoint t) = Complex.exp
      ((∑ j, (n j : ℂ) * (t j : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)) := by
  rw [← BX03.character_eq, BX03.character, Finset.sum_mul]
  apply congrArg Complex.exp
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Identify the concrete Lebesgue integral with the torus transform. -/
theorem analysis_eq (B : Residual b → ℂ) (n : Lattice b) :
    BX01.cellAnalysis B n = mFourierCoeff (B ∘ cut b) (-n) := by
  let g := fun t : Residual b => B t * Complex.exp
    ((∑ j, (n j : ℂ) * (t j : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I))
  change (∫ t in cube b, g t) = _
  rw [← (cut_preserving b).integral_comp (cut_embedding b) g, mFourierCoeff, neg_neg]
  simp only [g, ← character_phase, torus_cut, smul_eq_mul, Function.comp_apply]
  <;> simp only [mul_comm]

def lift (B : Residual b → ℂ) (hB : MemLp B 2 (volume.restrict (cube b))) : TorL2 b :=
  (hB.comp_measurePreserving (cut_preserving b)).toLp (B ∘ cut b)

theorem lift_ae (B : Residual b → ℂ) (hB : MemLp B 2 (volume.restrict (cube b))) :
    ⇑(lift B hB) =ᵐ[volume] B ∘ cut b :=
  (hB.comp_measurePreserving (cut_preserving b)).coeFn_toLp

theorem lift_coeff (B : Residual b → ℂ) (hB : MemLp B 2 (volume.restrict (cube b)))
    (n : Lattice b) : mFourierCoeff (lift B hB) (-n) = BX01.cellAnalysis B n := by
  rw [analysis_eq]
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [lift_ae B hB] with z hz
  rw [hz]

/-- Parseval for an arbitrary square-integrable cell, including the empty product. -/
theorem cell_parseval (B : Residual b → ℂ) (hB : MemLp B 2 (volume.restrict (cube b))) :
    HasSum (fun n => ‖BX01.cellAnalysis B n‖ ^ 2) (∫ t in cube b, ‖B t‖ ^ 2) := by
  have he : (∫ z, ‖lift B hB z‖ ^ 2) = ∫ t in cube b, ‖B t‖ ^ 2 := by
    rw [← (cut_preserving b).integral_comp (cut_embedding b) (fun t => ‖B t‖ ^ 2)]
    apply integral_congr_ae
    filter_upwards [lift_ae B hB] with z hz
    rw [hz, Function.comp_apply]
  have hs := (Equiv.neg (Lattice b)).hasSum_iff.mpr (hasSum_sq_mFourierCoeff (lift B hB))
  change HasSum (fun n => ‖mFourierCoeff (lift B hB) (-n)‖ ^ 2) _ at hs
  simpa only [lift_coeff, he] using hs

theorem cell_series (B : Residual b → ℂ) (hB : MemLp B 2 (volume.restrict (cube b))) :
    HasSum (fun n => BX01.cellAnalysis B n • mFourierLp 2 (-n)) (lift B hB) := by
  have hs := (Equiv.neg (Lattice b)).hasSum_iff.mpr (hasSum_mFourier_series_L2 (lift B hB))
  change HasSum (fun n => mFourierCoeff (lift B hB) (-n) • mFourierLp 2 (-n)) _ at hs
  simpa only [lift_coeff] using hs

theorem lift_recovers (B : Residual b → ℂ) (hB : MemLp B 2 (volume.restrict (cube b))) :
    (fun t => lift B hB (BX03.torusPoint t)) =ᵐ[volume.restrict (cube b)] B := by
  filter_upwards [(torus_preserving b).quasiMeasurePreserving.ae (lift_ae B hB),
    cut_torus_ae b] with t ht hc
  change lift B hB (BX03.torusPoint t) = B (cut b (BX03.torusPoint t)) at ht
  exact ht.trans (congrArg B hc)

theorem cell_injective {B C : Residual b → ℂ}
    (hB : MemLp B 2 (volume.restrict (cube b))) (hC : MemLp C 2 (volume.restrict (cube b)))
    (h : BX01.cellAnalysis B = BX01.cellAnalysis C) :
    B =ᵐ[volume.restrict (cube b)] C := by
  have hs := cell_series B hB
  rw [h] at hs
  have he := hs.unique (cell_series C hC)
  have hb := lift_recovers B hB
  rw [he] at hb
  exact hb.symm.trans (lift_recovers C hC)

/-- Every square-summable sequence is attained, with uniqueness up to null sets. -/
theorem cell_surjective (c : Lattice b → ℂ) (hc : Summable (fun n => ‖c n‖ ^ 2)) :
    ∃ B : Residual b → ℂ, MemLp B 2 (volume.restrict (cube b)) ∧ BX01.cellAnalysis B = c := by
  have hn := (Equiv.neg (Lattice b)).summable_iff.mpr hc
  change Summable (fun n => ‖c (-n)‖ ^ 2) at hn
  let v : ℓ²(Lattice b, ℂ) := ⟨fun n => c (-n), memℓp_gen (by
    simpa [Real.rpow_two] using hn)⟩
  let F : TorL2 b := mFourierBasis.repr.symm v
  refine ⟨(fun t => F (BX03.torusPoint t)),
    (MeasureTheory.Lp.memLp F).comp_measurePreserving (torus_preserving b), ?_⟩
  funext n
  rw [analysis_eq]
  have he : (fun t => F (BX03.torusPoint t)) ∘ cut b = ⇑F := by
    funext z
    simp only [Function.comp_apply, torus_cut]
  rw [he, ← mFourierBasis_repr]
  change mFourierBasis.repr (mFourierBasis.repr.symm v) (-n) = c n
  rw [LinearIsometryEquiv.apply_symm_apply]
  change c (- -n) = c n
  rw [neg_neg]

end EmporerAllDimensions.MixedParseval
end
