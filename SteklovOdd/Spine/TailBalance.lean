import Spine.WeightBounds
import Spine.HalfMean

/-! The two equal intervals have a known energy deficit. Centering at
their mean leaves enough room to move to a prescribed cutoff value. -/

namespace SteklovOdd

open Set

noncomputable def tailMean (v : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  halfMean (tailWeight t) (halfSeries v N) t

noncomputable def cutoffCenter (v : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (halfSeries v N (Real.pi*t/2) + halfSeries v N (Real.pi - Real.pi*t/2)) / 2

def TailBalance (v : ℕ → ℝ) (N : ℕ) (t : ℝ) : Prop :=
  (cutoffCenter v N t - tailMean v N t)^2 * (Real.pi*t) ≤
    (2 * oddCosRecip t - t) * halfCost (evenPart v N) N

theorem halfSeries_tail_shift (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (d : ℝ) :
    tailMass t (fun x => halfSeries v N x - d) =
      tailMass t (fun x => halfSeries v N x - tailMean v N t) +
        (d - tailMean v N t)^2 * (Real.pi*t) := by
  have hw := tailWeight_valid ht
  have hf := continuous_halfSeries v N
  have h : tailMean v N t * (Real.pi * t) =
      ∫ x in (0 : ℝ)..Real.pi, tailWeight t x * halfSeries v N x :=
    div_mul_cancel₀ _ (mul_pos Real.pi_pos ht.1).ne'
  rw [← tailWeight_mass ht (f := fun x => halfSeries v N x - d) (hf.sub continuous_const),
    ← tailWeight_mass ht (f := fun x => halfSeries v N x - tailMean v N t)
      (hf.sub continuous_const), hw.center_formula hf, hw.center_formula hf, ← h]
  ring

theorem balanced_tail_bound (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hb : TailBalance v N t) :
    tailMass t (fun x => halfSeries v N x - cutoffCenter v N t) ≤ oddCosRecip t * halfCost v N := by
  have hs := halfSeries_tail_deficit v N ht
  rw [halfSeries_tail_shift v N ht] at hs ⊢
  apply le_trans _ hs
  exact add_le_add (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (mul_pos Real.pi_pos ht.1).le)) hb

theorem balanced_excess (v : ℕ → ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hanti : AntitoneOn (halfSeries v N) (Icc (0 : ℝ) Real.pi))
    (hb : TailBalance v N t) :
    ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N := by
  let f (x : ℝ) := halfSeries v N x - cutoffCenter v N t
  have hf : Continuous f := (continuous_halfSeries v N).sub continuous_const
  have hu : AntitoneOn f (Icc (0 : ℝ) Real.pi) := fun _ hx _ hy h =>
    sub_le_sub (hanti hx hy h) le_rfl
  have he : f (Real.pi*t/2) = -f (Real.pi - Real.pi*t/2) := by
    unfold f cutoffCenter
    ring
  refine ⟨cutoffCenter v N t, (f (Real.pi*t/2))^2, sq_nonneg _, ?_⟩
  have h := (excessCost_eq_tailMass hf ht hu he).le.trans (balanced_tail_bound v N ht hb)
  simpa only [excessCost, f, sub_zero] using h

end SteklovOdd
