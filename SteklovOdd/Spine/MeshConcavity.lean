import Spine.MeshLimit
import Mathlib.Analysis.Convex.Slope
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! A vanishing quadratic correction permits a small error in the
finite differences without changing the limiting secant inequality. -/

namespace SteklovOdd

open Filter

noncomputable def correctedMesh (f : ℝ → ℝ) (n i : ℕ) : ℝ :=
  f (meshPoint n i) - (meshPoint n i) ^ 2 / (n : ℝ)

theorem tendsto_correctedMesh {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ioo (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => correctedMesh f n (meshIndex x n)) atTop (nhds (f x)) := by
  have ht := tendsto_mesh hx
  have hf : Tendsto (fun n => f (meshPoint n (meshIndex x n))) atTop (nhds (f x)) :=
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.comp ht
  have hq : Tendsto (fun n => (meshPoint n (meshIndex x n)) ^ 2 / (n : ℝ)) atTop (nhds 0) :=
    (ht.pow 2).div_atTop tendsto_natCast_atTop_atTop
  have h := hf.sub hq
  rw [sub_zero] at h
  exact h

theorem concaveOn_of_mesh_secants {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Ioo (0 : ℝ) 1))
    (h : ∀ M : ℕ, ∃ n ≥ M, ∀ i j k : ℕ, 0 < i → i < j → j < k → k < n →
      (meshPoint n j - meshPoint n i) * (correctedMesh f n k - correctedMesh f n j) ≤
      (meshPoint n k - meshPoint n j) * (correctedMesh f n j - correctedMesh f n i)) :
    ConcaveOn ℝ (Set.Ioo 0 1) f := by
  apply concaveOn_of_slope_anti_adjacent (convex_Ioo 0 1)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  have tx := tendsto_mesh hx
  have ty := tendsto_mesh hy
  have tz := tendsto_mesh hz
  have fx := tendsto_correctedMesh hc hx
  have fy := tendsto_correctedMesh hc hy
  have fz := tendsto_correctedMesh hc hz
  rw [div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy),
    mul_comm (f z - f y), mul_comm (f y - f x)]
  apply le_of_not_gt
  intro hgt
  have hbad := ((tz.sub ty).mul (fy.sub fx)).eventually_lt ((ty.sub tx).mul (fz.sub fy)) hgt
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((eventually_mesh_order hx.1 hxy hyz hz.2).and hbad)
  obtain ⟨n, hn, hsec⟩ := h M
  obtain ⟨ho, hlt⟩ := hM n hn
  exact (not_lt_of_ge (hsec (meshIndex x n) (meshIndex y n) (meshIndex z n)
    ho.1 ho.2.1 ho.2.2.1 ho.2.2.2)) hlt

end SteklovOdd
