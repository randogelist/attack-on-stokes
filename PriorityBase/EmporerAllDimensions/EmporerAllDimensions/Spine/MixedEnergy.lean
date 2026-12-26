import EmporerAllDimensions.Spine.MixedCells
import EmporerAllDimensions.Spine.MixedMeasure
import EmporerAllDimensions.Spine.MixedParseval
import Mathlib.MeasureTheory.Function.L2Space

/-! Spectral side of (5). Compare the true continuous weight inside each
frequency cell with its centre weight. Then sum over cells and components.
The physical Fourier transform is not used in this argument. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.MixedEnergy

open MeasureTheory MixedCells MixedParseval Filter
open scoped BigOperators Topology

variable {a b : ℕ}

def energy (a m : ℕ) (k : Lattice (a + b)) (B : Residual b → ℂ) : ℝ :=
  ∫ t in cube b, cellWeightSq a k t ^ m * ‖B t‖ ^ 2

def discrete (a m : ℕ) (k : Lattice (a + b)) (B : Residual b → ℂ) : ℝ :=
  weightSq k ^ m * ∫ t in cube b, ‖B t‖ ^ 2

theorem weight_continuous (a : ℕ) (k : Lattice (a + b)) :
    Continuous (cellWeightSq a k) := by
  unfold cellWeightSq
  refine continuous_const.add (continuous_const.mul ?_)
  apply continuous_finsetSum
  intro j _
  have hj : Continuous (fun θ : Residual b => frequency a k θ j) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [frequency_left]
      exact continuous_const
    · simp only [frequency_right]
      exact continuous_const.add (continuous_apply _)
  exact (continuous_pow 2).comp hj

theorem weighted_integrable (a m : ℕ) (k : Lattice (a + b))
    {B : Residual b → ℂ} (hB : MemLp B 2 (volume.restrict (cube b))) :
    IntegrableOn (fun t => cellWeightSq a k t ^ m * ‖B t‖ ^ 2) (cube b) := by
  have h := hB.norm.integrable_sq.const_mul (cellConstant b ^ (2 * m) * weightSq k ^ m)
  have hw : Continuous (fun t => cellWeightSq a k t ^ m) :=
    (continuous_pow m).comp (weight_continuous a k)
  apply h.mono' (hw.aestronglyMeasurable.mul hB.norm.integrable_sq.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) (MixedMeasure.cube_measurable b)] with t ht
  have hpos : 0 ≤ cellWeightSq a k t ^ m * ‖B t‖ ^ 2 := by unfold cellWeightSq; positivity
  change ‖cellWeightSq a k t ^ m * ‖B t‖ ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right (compare_powers a k t ht m).2 (sq_nonneg _)

theorem compare_energy (a m : ℕ) (k : Lattice (a + b))
    {B : Residual b → ℂ} (hB : MemLp B 2 (volume.restrict (cube b))) :
    (cellConstant b ^ (2 * m))⁻¹ * discrete a m k B ≤ energy a m k B ∧
    energy a m k B ≤ cellConstant b ^ (2 * m) * discrete a m k B := by
  have hi := weighted_integrable a m k hB
  have hs := hB.norm.integrable_sq
  unfold discrete energy
  constructor
  · rw [← mul_assoc, ← integral_const_mul]
    apply integral_mono_ae (hs.const_mul _) hi
    filter_upwards [ae_restrict_mem (μ := volume) (MixedMeasure.cube_measurable b)] with t ht
    exact mul_le_mul_of_nonneg_right (compare_powers a k t ht m).1 (sq_nonneg _)
  · rw [← mul_assoc, ← integral_const_mul]
    apply integral_mono_ae hi (hs.const_mul _)
    filter_upwards [ae_restrict_mem (μ := volume) (MixedMeasure.cube_measurable b)] with t ht
    exact mul_le_mul_of_nonneg_right (compare_powers a k t ht m).2 (sq_nonneg _)

abbrev Rows (a b : ℕ) := Lattice (a + b) → Residual b → ℂ

def coeffs (a b : ℕ) (B : Rows a b) : ScalarArray a b :=
  fun k => BX01.cellAnalysis (B k)

def part (a b m : ℕ) (A : ScalarArray a b) (p : PairIndex a b) : ℝ :=
  weightSq p.1 ^ m * ‖A p.1 p.2‖ ^ 2

theorem part_nonneg (a b m : ℕ) (A : ScalarArray a b) (p : PairIndex a b) :
    0 ≤ part a b m A p := by unfold part weightSq; positivity

theorem row_summable_iff (a b m : ℕ) (B : Rows a b)
    (hB : ∀ k, MemLp (B k) 2 (volume.restrict (cube b))) :
    Summable (part a b m (coeffs a b B)) ↔
      Summable (fun k => energy a m k (B k)) := by
  have row (k : Lattice (a + b)) :
      HasSum (fun n => part a b m (coeffs a b B) (k,n)) (discrete a m k (B k)) :=
    (cell_parseval (B k) (hB k)).mul_left (weightSq k ^ m)
  have he : (fun k => ∑' n, part a b m (coeffs a b B) (k,n)) =
      (fun k => discrete a m k (B k)) := funext fun k => (row k).tsum_eq
  rw [summable_prod_of_nonneg (part_nonneg a b m (coeffs a b B)), he]
  constructor
  · intro h
    refine Summable.of_nonneg_of_le ?_ (fun k => (compare_energy a m k (hB k)).2)
      (h.2.mul_left (cellConstant b ^ (2 * m)))
    intro k
    unfold energy
    exact integral_nonneg fun t => by unfold cellWeightSq; positivity
  · intro h
    refine ⟨fun k => (row k).summable, Summable.of_nonneg_of_le ?_ ?_
      (h.mul_left (cellConstant b ^ (2 * m)))⟩
    · intro k
      rw [← (row k).tsum_eq]
      exact tsum_nonneg (fun n => part_nonneg a b m (coeffs a b B) (k,n))
    · intro k
      exact (inv_mul_le_iff₀ (pow_pos (constant_pos b) (2 * m))).mp
        (compare_energy a m k (hB k)).1

theorem level_iff_parts (A : Coeff a b) (m : ℕ) :
    Summable (levelTerm A m) ↔ ∀ i, Summable (part a b m (A i)) := by
  constructor
  · intro h i
    refine Summable.of_nonneg_of_le (part_nonneg a b m (A i)) (fun p => ?_) h
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖A j p.1 p.2‖) (Finset.mem_univ i))
      (pow_nonneg (by unfold weightSq; positivity) m)
  · intro h
    have hs := hasSum_sum (s := Finset.univ)
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin (a + b)))) => (h i).hasSum)
    refine hs.summable.congr fun p => ?_
    simp only [part, levelTerm, Finset.mul_sum]

def coeffEnergy (a b m : ℕ) (B : Rows a b) : ℝ :=
  ∑' p, part a b m (coeffs a b B) p

def spectralEnergy (a b m : ℕ) (B : Rows a b) : ℝ :=
  ∑' k, energy a m k (B k)

/-- The comparison constants are uniform in the choice of cell spectra. -/
theorem total_bounds (a b m : ℕ) (B : Rows a b)
    (hB : ∀ k, MemLp (B k) 2 (volume.restrict (cube b)))
    (hs : Summable (fun k => energy a m k (B k))) :
    spectralEnergy a b m B ≤ cellConstant b ^ (2 * m) * coeffEnergy a b m B ∧
    coeffEnergy a b m B ≤ cellConstant b ^ (2 * m) * spectralEnergy a b m B := by
  let f := part a b m (coeffs a b B)
  have hf : Summable f := (row_summable_iff a b m B hB).mpr hs
  have he : (fun k => ∑' n, f (k,n)) = fun k => discrete a m k (B k) :=
    funext fun k => ((cell_parseval (B k) (hB k)).mul_left (weightSq k ^ m)).tsum_eq
  have hd := ((summable_prod_of_nonneg (f := f) (part_nonneg a b m _)).mp hf).2
  rw [he] at hd
  have htotal : coeffEnergy a b m B = ∑' k, discrete a m k (B k) := by
    change (∑' p, f p) = _
    rw [hf.tsum_prod, he]
  rw [htotal]
  unfold spectralEnergy
  constructor
  · exact (hs.tsum_le_tsum (fun k => (compare_energy a m k (hB k)).2)
      (hd.mul_left _)).trans_eq tsum_mul_left
  · exact (hd.tsum_le_tsum (fun k =>
      (inv_mul_le_iff₀ (pow_pos (constant_pos b) (2 * m))).mp (compare_energy a m k (hB k)).1)
      (hs.mul_left _)).trans_eq tsum_mul_left

/-- Apply this to cell differences to obtain the spectral part of the topology clause. -/
theorem tendsto_iff {ι : Type*} (l : Filter ι) (a b m : ℕ) (B : ι → Rows a b)
    (hB : ∀ i k, MemLp (B i k) 2 (volume.restrict (cube b)))
    (hs : ∀ i, Summable (fun k => energy a m k (B i k))) :
    Tendsto (fun i => coeffEnergy a b m (B i)) l (𝓝 0) ↔
      Tendsto (fun i => spectralEnergy a b m (B i)) l (𝓝 0) := by
  have hd (i : ι) : 0 ≤ coeffEnergy a b m (B i) :=
    tsum_nonneg (part_nonneg a b m (coeffs a b (B i)))
  have he (i : ι) : 0 ≤ spectralEnergy a b m (B i) := by
    unfold spectralEnergy energy
    exact tsum_nonneg fun k => integral_nonneg fun t => by unfold cellWeightSq; positivity
  have h (i : ι) := total_bounds a b m (B i) (hB i) (hs i)
  constructor
  · intro ht
    apply squeeze_zero he (fun i => (h i).1)
    simpa only [mul_zero] using ht.const_mul (cellConstant b ^ (2 * m))
  · intro ht
    apply squeeze_zero hd (fun i => (h i).2)
    simpa only [mul_zero] using ht.const_mul (cellConstant b ^ (2 * m))

abbrev Spectra (a b : ℕ) := Fin (a + b) → Rows a b

def coordinates (a b : ℕ) (B : Spectra a b) : Coeff a b :=
  fun i => coeffs a b (B i)

def InCells (a b : ℕ) (B : Spectra a b) : Prop :=
  ∀ i k, MemLp (B i k) 2 (volume.restrict (cube b))

def FiniteEnergy (a b : ℕ) (B : Spectra a b) : Prop :=
  ∀ m i, Summable (fun k => energy a m k (B i k))

theorem levels_iff_energy (a b : ℕ) (B : Spectra a b) (hB : InCells a b B) :
    AllLevels (coordinates a b B) ↔ FiniteEnergy a b B := by
  unfold AllLevels FiniteEnergy
  exact forall_congr' fun m => (level_iff_parts (coordinates a b B) m).trans
    (forall_congr' fun i => row_summable_iff a b m (B i) (hB i))

/-- The weighted inverse of the cell-analysis step in (2), before physical inversion. -/
theorem weighted_range (A : Coeff a b) :
    AllLevels A ↔ ∃ B : Spectra a b, InCells a b B ∧ FiniteEnergy a b B ∧
      coordinates a b B = A := by
  constructor
  · intro h
    have rows (i : Fin (a + b)) (k : Lattice (a + b)) :
        ∃ B : Residual b → ℂ, MemLp B 2 (volume.restrict (cube b)) ∧
          BX01.cellAnalysis B = A i k := by
      apply cell_surjective
      have hi := (level_iff_parts A 0).mp (h 0) i
      have hk := ((summable_prod_of_nonneg (part_nonneg a b 0 (A i))).mp hi).1 k
      simpa only [part, pow_zero, one_mul] using hk
    let B : Spectra a b := fun i k => (rows i k).choose
    have hB : InCells a b B := fun i k => (rows i k).choose_spec.1
    have he : coordinates a b B = A :=
      funext fun i => funext fun k => (rows i k).choose_spec.2
    exact ⟨B, hB, (levels_iff_energy a b B hB).mp (he.symm ▸ h), he⟩
  · rintro ⟨B,hB,hE,rfl⟩
    exact (levels_iff_energy a b B hB).mpr hE

theorem unique_rows (a b : ℕ) {B C : Spectra a b} (hB : InCells a b B) (hC : InCells a b C)
    (he : coordinates a b B = coordinates a b C) (i : Fin (a + b)) (k : Lattice (a + b)) :
    B i k =ᵐ[volume.restrict (cube b)] C i k :=
  cell_injective (hB i k) (hC i k) (congrFun (congrFun he i) k)

end EmporerAllDimensions.MixedEnergy
end
