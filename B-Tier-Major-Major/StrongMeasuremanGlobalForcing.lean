import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Gluing the forcing coordinate across all finite horizons

These lemmas use the ordinary unweighted Bochner space on the positive half-line.
The hypotheses refer only to restrictions of the forcing and one common bound on
their finite-window norms. No global chart or admission predicate is assumed.
-/

open Filter Set MeasureTheory
open scoped ENNReal

namespace StrongMeasureman.GlobalForcing

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

def window (n : ℕ) : Set ℝ := Icc 0 ((n : ℝ) + 1)

private theorem measurable_window (n : ℕ) : MeasurableSet (window n) := measurableSet_Icc

private theorem mono_window : Monotone window :=
  fun i j h => Icc_subset_Icc_right (show (i:ℝ)+1 ≤ (j:ℝ)+1 by exact_mod_cast Nat.add_le_add_right h 1)

private theorem floor_mem {t : ℝ} (ht : 0 ≤ t) : t ∈ window ⌊t⌋₊ :=
  ⟨ht, (Nat.lt_floor_add_one t).le⟩

private theorem union_window : (⋃ n, window n) = Ici 0 := by
  ext t
  exact ⟨fun h => let ⟨_, hi⟩ := mem_iUnion.mp h; hi.1,
    fun h => mem_iUnion.mpr ⟨_, floor_mem h⟩⟩

private theorem square_bound (f : ℝ → E) (μ : Measure ℝ) (C : ℝ≥0∞) :
    eLpNorm f 2 μ ≤ C ↔ (∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μ) ≤ C ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  exact ENNReal.rpow_inv_le_iff (by norm_num)

abbrev Local (E : Type*) [NormedAddCommGroup E] (n : ℕ) :=
  Lp E 2 (volume.restrict (window n))

abbrev HalfLine (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (volume.restrict (Ici (0 : ℝ)))

omit [NormedAddCommGroup E] in
theorem ae_of_windows {u v : ℝ → E}
    (h : ∀ n, u =ᵐ[volume.restrict (window n)] v) :
    u =ᵐ[volume.restrict (Ici (0 : ℝ))] v := by
  rw [← union_window]
  exact (ae_restrict_iUnion_iff window (fun t => u t = v t)).mpr h

/-- Compatible L² forcing on the integer windows glues uniquely to a single
half-line L² force of the same uniform norm bound. -/
theorem glue (f : ∀ n : ℕ, Local E n)
    (compatible : ∀ i j : ℕ, i ≤ j → ⇑(f i) =ᵐ[volume.restrict (window i)] ⇑(f j))
    {C : ℝ} (hC : 0 ≤ C) (bound : ∀ n, ‖f n‖ ≤ C) :
    ∃! F : HalfLine E, ‖F‖ ≤ C ∧
      ∀ n, ⇑F =ᵐ[volume.restrict (window n)] ⇑(f n) := by
  let v (t : ℝ) := f ⌊t⌋₊ t
  have pairs : ∀ᵐ t : ℝ, ∀ i j : ℕ, t ∈ window i → t ∈ window j → f i t = f j t := by
    refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))
    rcases le_total i j with hij | hji
    · filter_upwards [(ae_restrict_iff' (measurable_window i)).mp (compatible i j hij)] with t h
      exact fun hi _ => h hi
    · filter_upwards [(ae_restrict_iff' (measurable_window j)).mp (compatible j i hji)] with t h
      exact fun _ hj => (h hj).symm
  have hv (n : ℕ) : v =ᵐ[volume.restrict (window n)] ⇑(f n) := by
    apply (ae_restrict_iff' (measurable_window n)).mpr
    filter_upwards [pairs] with t h ht
    exact h _ _ (floor_mem ht.1) ht
  have meas : AEStronglyMeasurable v (volume.restrict (Ici 0)) := by
    rw [← union_window, aestronglyMeasurable_iUnion_iff]
    exact fun n => (Lp.memLp (f n)).1.congr (hv n).symm
  have local_bound (n : ℕ) : eLpNorm v 2 (volume.restrict (window n)) ≤ ENNReal.ofReal C := by
    rw [eLpNorm_congr_ae (hv n), ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (bound n)
  have global_bound : eLpNorm v 2 (volume.restrict (Ici 0)) ≤ ENNReal.ofReal C := by
    rw [square_bound, ← union_window, setLIntegral_iUnion_of_directed _ mono_window.directed_le]
    exact iSup_le (fun n => (square_bound v _ _).mp (local_bound n))
  have mem : MemLp v 2 (volume.restrict (Ici 0)) :=
    ⟨meas, global_bound.trans_lt ENNReal.ofReal_lt_top⟩
  let F := mem.toLp v
  have rep (n : ℕ) : ⇑F =ᵐ[volume.restrict (window n)] ⇑(f n) := by
    have leμ : volume.restrict (window n) ≤ volume.restrict (Ici (0 : ℝ)) :=
      Measure.restrict_mono_set volume (fun _ ht => ht.1)
    exact (mem.coeFn_toLp.filter_mono (ae_mono leμ)).trans (hv n)
  refine ⟨F, ⟨?_, rep⟩, ?_⟩
  · rw [show ‖F‖ = _ from Lp.norm_toLp v mem]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top global_bound).trans_eq (ENNReal.toReal_ofReal hC)
  · intro G hG
    apply Lp.ext
    exact ae_of_windows (fun n => (hG.2 n).trans (rep n).symm)

#print axioms glue
end
end StrongMeasureman.GlobalForcing
