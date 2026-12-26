import Spine.FoldComparison
import Spine.LowerTangents

namespace SteklovOdd

open Set

structure FoldContact (k : ℝ → ℝ) (F : ℝ → ℝ) (t : ℝ) extends FoldEigen k where
  value : F t = t / 2 * p
  lower : ∃ f : ℝ → ℝ, HasDerivAt f toFoldEigen.rate t ∧ f t = F t ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, f x ≤ F x

private theorem scale_continuity {F : ℝ → ℝ} (hm : MonotoneOn F (Ioo (0 : ℝ) 1))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ F t = t * d ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, x ≤ t → x * d ≤ F x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, t ≤ x → F x ≤ x * d)) :
    ContinuousOn F (Ioo 0 1) := by
  intro t ht
  obtain ⟨d, hd, he, hl, hr⟩ := h t ht
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε
  refine ⟨ε / d, div_pos hε hd, ?_⟩
  intro x hx hdist
  rw [lt_div_iff₀ hd, Real.dist_eq] at hdist
  rw [Real.dist_eq]
  rcases le_total x t with hxt | htx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm hx ht hxt))]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxt)] at hdist
    linarith only [he, hl x hx hxt, hdist]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm ht hx htx))]
    rw [abs_of_nonneg (sub_nonneg.mpr htx)] at hdist
    linarith only [he, hr x hx htx, hdist]

theorem concaveOn_of_fold_contacts {K : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {b : ℝ} (hb : b ≤ 1)
    (hk : ∀ t ∈ Ioo (0 : ℝ) 1, GoodFold (K t))
    (hkl : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, t ≤ u →
      ∀ s ∈ Icc (0 : ℝ) 2, K u s ≤ K t s)
    (hgap : ∀ t ∈ Ioo (0 : ℝ) b, ∀ u ∈ Ioo (0 : ℝ) b, t ≤ u →
      AntitoneOn (fun s => K u s - K t s) (Icc (0 : ℝ) 2))
    (hm : MonotoneOn F (Ioo (0 : ℝ) 1))
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, Nonempty (FoldContact (K t) F t)) :
    ConcaveOn ℝ (Ioo 0 b) F := by
  classical
  let C := fun t ht => Classical.choice (hc t ht)
  have sub : Ioo (0 : ℝ) b ⊆ Ioo (0 : ℝ) 1 := fun _ h => ⟨h.1, h.2.trans_le hb⟩
  have hcont : ContinuousOn F (Ioo 0 1) := by
    apply scale_continuity hm
    intro t ht
    refine ⟨(C t ht).p / 2, half_pos (C t ht).hp, by rw [(C t ht).value]; ring, ?_, ?_⟩
    · intro x hx hxt
      have hh := (C x hx).ordered (C t ht).toFoldEigen (hk x hx) (hk t ht) (hkl x hx t ht hxt)
      rw [(C x hx).value]
      linarith only [mul_le_mul_of_nonneg_left hh hx.1.le]
    · intro x hx htx
      have hh := (C t ht).ordered (C x hx).toFoldEigen (hk t ht) (hk x hx) (hkl t ht x hx htx)
      rw [(C x hx).value]
      linarith only [mul_le_mul_of_nonneg_left hh hx.1.le]
  let d := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then (C t ht).rate else 0
  apply concaveOn_of_lower_tangents (d := d) (hcont.mono sub)
  · intro t ht u hu htu
    simp only [d, dif_pos (sub ht), dif_pos (sub hu)]
    exact (C t (sub ht)).rate_le (C u (sub hu)).toFoldEigen (hk t (sub ht)) (hk u (sub hu))
      (hkl t (sub ht) u (sub hu) htu) (hgap t ht u hu htu)
  · intro t ht
    obtain ⟨f, hd, he, hle⟩ := (C t (sub ht)).lower
    simp only [d, dif_pos (sub ht)]
    exact ⟨f, hd, he, fun x hx => hle x (sub hx)⟩

end SteklovOdd
