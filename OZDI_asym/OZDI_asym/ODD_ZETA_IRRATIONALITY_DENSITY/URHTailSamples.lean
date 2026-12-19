import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHHalfBound
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHTailRigidity

/-!
# Recover all odd values from any tail of half rows

Only the direct differences are required to tend to zero.
The existing positive majorant gives this unconditionally at the true samples.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter OZDIAsym.OddDensity
open scoped Topology

def directRow (y : ℕ → ℝ) (j : ℕ) : ℂ := ((1 + y j : ℝ) : ℂ)

theorem direct_vanishing : Vanishing (directRow centered) := by
  have ht : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  unfold Vanishing
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  have he : directRow centered = (fun j : ℕ => riemannZeta (3 + 2 * (j:ℂ))) :=
    centered_direct_eq
  rw [he]
  exact squeeze_zero (fun _ => norm_nonneg _) major_bound ht

def TailData (y : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ y j) ∧ (∀ᶠ m : ℕ in atTop, HalfRow y m) ∧ Vanishing (directRow y)

theorem centered_tail : TailData centered := by
  refine ⟨?_, Eventually.of_forall centered_half_rows, direct_vanishing⟩
  intro j
  rw [← (Anchored.centered_sites j).tsum_eq]
  exact tsum_nonneg fun _ => by positivity

private theorem tail_bound {y : ℕ → ℝ} (hn : ∀ j, 0 ≤ y j)
    (N : ℕ) (h : ∀ m, N ≤ m → HalfRow y m) :
    ∃ B : ℝ, ∀ j, |y j| ≤ B := by
  refine ⟨(∑ j ∈ Finset.range N, |y j|) + 1, ?_⟩
  intro j
  rcases lt_or_ge j N with hj | hj
  · exact (Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hj)).trans (le_add_of_nonneg_right zero_le_one)
  · exact (nonneg_one_bound hn (h j hj)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem tail_samples_unique {y : ℕ → ℝ} (h : TailData y) : y = centered := by
  obtain ⟨hn, hr, hv⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  obtain ⟨A,hA⟩ := tail_bound hn N hN
  obtain ⟨B,hB⟩ := centered_bounded
  let d := fun j => ((y j - centered j : ℝ) : ℂ)
  have he : d = fun j => directRow y j - directRow centered j := by
    funext j
    rw [directRow, directRow, ← Complex.ofReal_sub, add_sub_add_left_eq_sub]
  have hb (j : ℕ) : ‖d j‖ ≤ A+B := by
    dsimp only [d]
    rw [Complex.ofReal_sub]
    refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add (hA j) (hB j)
  have hd : Vanishing d := by rw [he]; exact hv.sub direct_vanishing
  have hz : d = 0 := eventual_kernel_zero hb hd N
    fun m hm => half_difference (hN m hm) (centered_half_rows m)
  funext j
  have hj : ((y j - centered j : ℝ) : ℂ) = 0 := congrFun hz j
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hj)

theorem tail_data_iff (y : ℕ → ℝ) : TailData y ↔ y = centered :=
  ⟨tail_samples_unique, fun he => he.symm ▸ centered_tail⟩

#print axioms direct_vanishing
#print axioms centered_tail
#print axioms tail_samples_unique
#print axioms tail_data_iff

end Secondgen.Admission.OddURH

end
