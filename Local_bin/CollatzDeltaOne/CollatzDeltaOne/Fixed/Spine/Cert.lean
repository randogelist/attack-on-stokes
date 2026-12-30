import CollatzDeltaOne.Fixed.Spine.Shell
import CollatzDeltaOne.Spine.Witness

/-! A sufficient test at one finite scale for the density of starts
reaching 1. Neither a uniform bound on the hitting time nor a positive
lower density of a predecessor set is assumed. -/
namespace CollatzDeltaOne.Fixed
open Filter Topology Inverse
set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable def witnessedMass (Y T : ℕ) : ℝ :=
  ∑ n ∈ (witnessed (2*Y) T).filter (fun n => Y < n), (n : ℝ)⁻¹

noncomputable def upperMass (Y : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc (2*Y) (3*Y), (n : ℝ)⁻¹

theorem finite_crossing (Y T : ℕ) :
    witnessedMass Y T - upperMass Y ≤ 2 * signed (3*Y) := by
  have hlo : witnessedMass Y T ≤ reciprocal (2*Y) - reciprocal Y := by
    rw [reciprocal_interval (by omega : Y ≤ 2*Y)]
    unfold witnessedMass
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
    intro n hn
    obtain ⟨hw, hy⟩ := Finset.mem_filter.mp hn
    obtain ⟨hi, k, _, hk⟩ := (mem_witnessed _ _ n).mp hw
    obtain ⟨hp, hu⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_sdiff.mpr ⟨(mem_hits _ _).mpr ⟨hu, hp, k, hk⟩,
      fun h => (not_le_of_gt hy) ((mem_hits _ _).mp h).1⟩
  have hhi : reciprocal (3*Y) - reciprocal (2*Y) ≤ upperMass Y := by
    rw [reciprocal_interval (by omega : 2*Y ≤ 3*Y)]
    unfold upperMass
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
    intro n hn
    obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hb, hh⟩ := (mem_hits _ _).mp hu
    exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge (fun he => hl ((mem_hits _ _).mpr ⟨he, hh⟩)), hb⟩
  rw [signed_crossing]
  linarith only [hlo, hhi]

/-- At scale 3Y the price for replacing twice the signed cutoff by
twice the limiting flux is C/m². -/
theorem finite_bound {C A : ℝ} (hc : ShellBound C)
    (ha : Tendsto signed atTop (𝓝 A)) {m Y : ℕ}
    (hm : 4 ≤ m) (hy : 2^m ≤ 3*Y) (T : ℕ) :
    witnessedMass Y T - upperMass Y - C / (m : ℝ)^2 ≤ 2*A := by
  have he := (abs_le.mp (signed_error hc ha hm hy)).1
  have hh : C / (m : ℝ)^2 = 2 * tailError C m := by
    unfold tailError
    have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    field_simp
    <;> ring
  rw [hh]
  linarith only [he, finite_crossing Y T]

/-- This receiver can be checked without importing the histogram,
the fixed-depth window calculation, or the rank comparison. -/
theorem of_single_interval {C : ℝ} (hc : ShellBound C)
    {m Y T : ℕ} (hm : 4 ≤ m) (hy : 2^m ≤ 3*Y)
    (hw : upperMass Y + C / (m : ℝ)^2 < witnessedMass Y T) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨A, hs⟩ := signed_limit hc
  have hpos : 0 < A := by linarith only [hw, finite_bound hc hs hm hy T]
  obtain ⟨ht, hu⟩ := basin hs hpos.le
  exact ⟨A / drift, div_pos hpos drift_pos, hu, ht⟩

end CollatzDeltaOne.Fixed
