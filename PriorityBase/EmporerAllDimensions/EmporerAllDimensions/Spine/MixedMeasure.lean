import EmporerAllDimensions.Spine.BX01
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Exact transport from counting times Lebesgue measure to counting times the
half-open residual cube. The results include an unconditional sum of Bochner
integrals for integrable data and a measure identity for the BX01 equivalence. -/

set_option autoImplicit false

namespace EmporerAllDimensions.MixedMeasure

noncomputable section

open MeasureTheory EmporerAllDimensions.BX01
open scoped ENNReal BigOperators

variable {a b : ℕ}

theorem cube_eq_pi (b : ℕ) :
    cube b = Set.pi Set.univ (fun _ : Fin b => Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) := by
  ext x
  simp [cube, Set.mem_pi]

theorem cube_measurable (b : ℕ) : MeasurableSet (cube b) := by
  rw [cube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem cube_volume (b : ℕ) : volume (cube b) = 1 := by
  rw [cube_eq_pi, Real.volume_pi_Ico]
  norm_num

def offset (k : Lattice b) : Residual b := fun j => (k j : ℝ)

def cell (k : Lattice b) : Set (Residual b) := assemble k '' cube b

theorem assemble_embedding (k : Lattice b) : MeasurableEmbedding (assemble k) :=
  (MeasurableEquiv.addLeft (offset k)).measurableEmbedding

theorem assemble_preserving (k : Lattice b) :
    MeasurePreserving (assemble k) volume volume :=
  measurePreserving_add_left (volume : Measure (Residual b)) (offset k)

theorem cell_measurable (k : Lattice b) : MeasurableSet (cell k) :=
  (assemble_embedding k).measurableSet_image.mpr (cube_measurable b)

theorem mem_cell_iff (k : Lattice b) (x : Residual b) : x ∈ cell k ↔ centre x = k := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact centre_assemble k t ht
  · rintro rfl
    exact ⟨remainder x, remainder_mem x, (euclideanCells b).symm_apply_apply x⟩

theorem pairwise_cells (b : ℕ) :
    Pairwise fun k l : Lattice b => Disjoint (cell k) (cell l) := by
  intro k l hkl
  refine Set.disjoint_left.mpr fun x hk hl => hkl ?_
  exact ((mem_cell_iff k x).mp hk).symm.trans ((mem_cell_iff l x).mp hl)

theorem cells_cover (b : ℕ) : (⋃ k : Lattice b, cell k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨centre x, (mem_cell_iff _ _).mpr rfl⟩

theorem lintegral_cell (k : Lattice b) (f : Residual b → ℝ≥0∞) :
    (∫⁻ x in cell k, f x) = ∫⁻ t in cube b, f (assemble k t) :=
  ((assemble_preserving k).restrict_image_emb (assemble_embedding k) (cube b)
    |>.lintegral_comp_emb (assemble_embedding k) f).symm

/-- No regularity or finiteness hypothesis is necessary for lower integrals. -/
theorem lintegral_partition (f : Residual b → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' k : Lattice b, ∫⁻ t in cube b, f (assemble k t) := by
  have h := lintegral_iUnion (μ := volume) (cell_measurable (b := b)) (pairwise_cells b) f
  simpa only [cells_cover, Measure.restrict_univ, lintegral_cell] using h

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_cell (k : Lattice b) (f : Residual b → E) :
    (∫ x in cell k, f x) = ∫ t in cube b, f (assemble k t) :=
  (assemble_preserving k).setIntegral_image_emb (assemble_embedding k) f (cube b)

theorem hasSum_integral_partition {f : Residual b → E} (hf : Integrable f) :
    HasSum (fun k : Lattice b => ∫ t in cube b, f (assemble k t)) (∫ x, f x) := by
  have h := hasSum_integral_iUnion (cell_measurable (b := b)) (pairwise_cells b)
    (hf.integrableOn (s := ⋃ k : Lattice b, cell k))
  simpa only [cells_cover, Measure.restrict_univ, integral_cell] using h

theorem integral_partition {f : Residual b → E} (hf : Integrable f) :
    (∫ x, f x) = ∑' k : Lattice b, ∫ t in cube b, f (assemble k t) :=
  (hasSum_integral_partition hf).tsum_eq.symm

end Bochner

/-- Counting on the discrete periodic frequencies times Lebesgue on the rest. -/
def dualMeasure (a b : ℕ) : Measure (Lattice a × Residual b) :=
  Measure.count.prod volume

/-- The extension of the inverse cell map to unrestricted residual vectors. -/
def glue (a b : ℕ) (p : Lattice (a + b) × Residual b) : Lattice a × Residual b :=
  (((join a b).symm p.1).1, assemble ((join a b).symm p.1).2 p.2)

theorem measurable_glue (a b : ℕ) : Measurable (glue a b) := by
  have hd := measurable_of_countable (fun k : Lattice (a + b) => ((join a b).symm k).1)
  have he := measurable_of_countable
    (fun k : Lattice (a + b) => offset ((join a b).symm k).2)
  exact (hd.comp measurable_fst).prodMk ((he.comp measurable_fst).add measurable_snd)

/-- All mixed frequencies, grouped by the single lattice of cell centres. -/
theorem lintegral_mixed (f : Lattice a × Residual b → ℝ≥0∞)
    (hf : AEMeasurable f (dualMeasure a b)) :
    (∫⁻ p, f p ∂dualMeasure a b) =
      ∑' k : Lattice (a + b), ∫⁻ t in cube b, f (glue a b (k, t)) := by
  unfold dualMeasure at hf ⊢
  rw [lintegral_prod f hf, lintegral_count]
  let F : Lattice (a + b) → ℝ≥0∞ := fun k => ∫⁻ t in cube b, f (glue a b (k, t))
  change (∑' u : Lattice a, ∫⁻ x : Residual b, f (u, x)) = ∑' k, F k
  rw [← (join a b).tsum_eq F, ENNReal.tsum_prod']
  refine tsum_congr fun u => ?_
  simpa only [F, glue, Equiv.symm_apply_apply] using
    (lintegral_partition (fun x : Residual b => f (u, x)))

theorem glue_preserving (a b : ℕ) :
    MeasurePreserving (glue a b) (Measure.count.prod (volume.restrict (cube b)))
      (dualMeasure a b) := by
  have hg := measurable_glue a b
  refine ⟨hg, (Measure.ext_iff_lintegral _).mpr ?_⟩
  intro f hf
  have hfg : AEMeasurable (fun z => f (glue a b z))
      (Measure.count.prod (volume.restrict (cube b))) := (hf.comp hg).aemeasurable
  rw [lintegral_map hf hg, lintegral_prod (fun z => f (glue a b z)) hfg, lintegral_count]
  exact (lintegral_mixed f hf.aemeasurable).symm

/-- The actual cube subtype carries the induced Lebesgue measure. -/
def cellMeasure (a b : ℕ) : Measure (Lattice (a + b) × ↥(cube b)) :=
  Measure.count.prod (volume.comap (Subtype.val : ↥(cube b) → Residual b))

theorem inverse_cells_preserving (a b : ℕ) :
    MeasurePreserving (cells a b).symm (cellMeasure a b) (dualMeasure a b) := by
  have hq : MeasurePreserving (Subtype.val : ↥(cube b) → Residual b)
      (volume.comap Subtype.val) (volume.restrict (cube b)) :=
    measurePreserving_subtype_coe (cube_measurable b)
  letI : SigmaFinite (volume.comap (Subtype.val : ↥(cube b) → Residual b)) := hq.sigmaFinite
  have hi := MeasurePreserving.id (Measure.count : Measure (Lattice (a + b)))
  exact (glue_preserving a b).comp (hi.prod hq)

theorem measurable_centre (b : ℕ) : Measurable (centre (b := b)) := by
  refine measurable_pi_iff.mpr fun j => ?_
  have hj : Measurable (fun x : Residual b => x j) :=
    measurable_pi_apply (X := fun _ : Fin b => ℝ) j
  exact (hj.add_const (1 / 2 : ℝ)).floor

theorem measurable_cells (a b : ℕ) : Measurable (cells a b) := by
  have hc := measurable_centre b
  have hr : Measurable (remainder (b := b)) :=
    measurable_id.sub ((measurable_of_countable (offset (b := b))).comp hc)
  have ht : Measurable (fun x : Residual b => (⟨remainder x, remainder_mem x⟩ : ↥(cube b))) :=
    hr.subtype_mk
  have hj := measurable_of_countable (join a b)
  exact (hj.comp (measurable_fst.prodMk (hc.comp measurable_snd))).prodMk
    (ht.comp measurable_snd)

/-- BX01.cells is measure preserving in both directions, including b = 0. -/
theorem cells_preserving (a b : ℕ) :
    MeasurePreserving (cells a b) (dualMeasure a b) (cellMeasure a b) := by
  have hi := inverse_cells_preserving a b
  have hc := measurable_cells a b
  refine ⟨hc, ?_⟩
  rw [← hi.map_eq, Measure.map_map hc hi.measurable, Equiv.self_comp_symm, Measure.map_id]

end

end EmporerAllDimensions.MixedMeasure
