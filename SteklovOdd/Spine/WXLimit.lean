import Spine.WXDeficit
import Spine.WXRate

/-! Any strict improvement on a limiting cell forces its energy to vanish. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory

theorem WXCut.vanish_of_improvement {k : ℕ} {Γ : Set ℝ} {α q : ℝ} (C : WXCut k Γ α q)
    (hm : MeasurableSet Γ) (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hmr : MirrorInequality Γ) (hk : 0 < k) (hq : 0 < q) (i : Fin (k+1))
    {c : ℝ} (hc : 0 ≤ c) (hgap : C.cellWidth C.z₀ i.val * c < q)
    (hr : ∀ᶠ j in atTop, WXRate
      (sectorWeight Γ (C.cutPoint (C.z j) i.val) (C.cutPoint (C.z j) (i.val+1))) c) :
    Tendsto (fun j => C.cellEnergy j i) atTop (𝓝 0) := by
  obtain ⟨p, hp, hpq⟩ := exists_between hgap
  have he : ∀ᶠ j in atTop, C.cellWidth (C.z j) i.val * c < p :=
    ((C.tendsto_cellWidth i.val).mul_const c).eventually (Iio_mem_nhds hp)
  let δ := (q-p) / Real.pi
  have hd : 0 < δ := div_pos (sub_pos.mpr hpq) Real.pi_pos
  have hlim := (C.tendsto_deficit hm hΓ hmr hk hq i).div_const δ
  rw [zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun j => C.cellEnergy_nonneg hq j i)) ?_
  filter_upwards [hr, he] with j hj hle
  have hu : C.cellMass j i ≤ C.cellWidth (C.z j) i.val*c/Real.pi * C.cellEnergy j i :=
    wx_cell_bound_of_rate hm (C.p j) (C.cutPoint_lt hq (C.z j) i.val)
      (C.cell_halfWeight hm hq (C.z j) i.val) (C.cell_zero j i) hc hj
  have hu' := hu.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (show C.cellWidth (C.z j) i.val*c < p from hle).le Real.pi_pos.le)
    (C.cellEnergy_nonneg hq j i))
  apply (le_div_iff₀ hd).mpr
  change C.cellEnergy j i * ((q-p) / Real.pi) ≤ q / Real.pi * C.cellEnergy j i - C.cellMass j i
  rw [sub_div, mul_sub, mul_comm _ (q / Real.pi), mul_comm _ (p / Real.pi)]
  exact sub_le_sub_left hu' _

#print axioms WXCut.vanish_of_improvement

end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory

theorem WXCut.sharp_of_nonvanishing {k : ℕ} {Γ : Set ℝ} {α q : ℝ} (C : WXCut k Γ α q)
    (hm : MeasurableSet Γ) (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hmr : MirrorInequality Γ) (hk : 0 < k) (hq : 0 < q) (i : Fin (k+1))
    (hn : ¬ Tendsto (fun j => C.cellEnergy j i) atTop (𝓝 0))
    (hop : ∀ {a b c c' : ℝ}, a < b → 0 ≤ c → c < c' → WXRate (sectorWeight Γ a b) c →
      ∀ᶠ u : ℝ × ℝ in 𝓝 (a,b), WXRate (sectorWeight Γ u.1 u.2) c')
    (c : ℝ) (hc : 0 ≤ c)
    (hr : WXRate (sectorWeight Γ (C.cutPoint C.z₀ i.val) (C.cutPoint C.z₀ (i.val+1))) c) :
    q ≤ C.cellWidth C.z₀ i.val * c := by
  refine le_of_not_gt fun hlt => ?_
  have hw : 0 < C.cellWidth C.z₀ i.val := sub_pos.mpr (C.cutPoint_lt hq C.z₀ i.val)
  obtain ⟨d, hcd, hd⟩ := exists_between ((lt_div_iff₀' hw).mpr hlt)
  apply hn
  apply C.vanish_of_improvement hm hΓ hmr hk hq i (hc.trans hcd.le) ((lt_div_iff₀' hw).mp hd)
  exact ((C.tendsto_cutPoint i.val).prodMk_nhds (C.tendsto_cutPoint (i.val+1))).eventually
    (hop (C.cutPoint_lt hq C.z₀ i.val) hc hcd hr)

#print axioms WXCut.sharp_of_nonvanishing

end SteklovOdd
