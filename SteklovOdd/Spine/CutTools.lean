import Spine.MovingCuts
import Spine.WeightedCuts
import Spine.TrialContinuity
import Spine.TrialExistence

/-! Equal-cost partitions for a possibly discontinuous angular density. -/

namespace SteklovOdd

open MeasureTheory

/-- All sectors have the prescribed affine cost. The same partition works
for all trial tuples, and translating its parameter cycles the moment rows. -/
theorem exists_affine_cuts {ρ : ℝ → ℝ} {d s T α Q : ℝ}
    (hd : 0 < d) (hs : 0 ≤ s)
    (hi : ∀ a b, IntervalIntegrable ρ volume a b)
    (hr : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) (hp : Function.Periodic ρ T)
    (hm : (∫ x in (0 : ℝ)..T, ρ x) = T * α) (hQ : Q = T * (d + s * α)) :
    ∃ X : ℝ → ℝ, Continuous X ∧ StrictMono X ∧ X 0 = 0 ∧
      (∀ z, X (z + Q) = X z + T) ∧
      ∀ z q : ℝ, 0 < q →
        ∃ t ∈ Set.Icc (0 : ℝ) 1,
          (∫ x in X z..X (z + q), ρ x) = (X (z + q) - X z) * t ∧
          (X (z + q) - X z) * (d + s * t) = q := by
  let w : ℝ → ℝ := fun x => d + s * ρ x
  have hw (x : ℝ) : d ≤ w x := le_add_of_nonneg_right (mul_nonneg hs (hr x).1)
  have hwi (a b : ℝ) : IntervalIntegrable w volume a b :=
    intervalIntegrable_const.add ((hi a b).const_mul s)
  have hwp : Function.Periodic w T := by
    intro x
    simp only [w, hp x]
  have hwt : (∫ x in (0 : ℝ)..T, w x) = Q := by
    unfold w
    rw [affine_weight_integral (hi 0 T), sub_zero, hm, hQ]
    ring
  obtain ⟨X, hc, hx, h0, ht, he⟩ := exists_weighted_cuts hd hw hwi hwp hwt
  refine ⟨X, hc, hx, h0, ht, ?_⟩
  intro z q hq
  have hab := hx (lt_add_of_pos_right z hq)
  obtain ⟨hf, hcost⟩ := affine_cut_fraction (hi _ _) hr hab (he z q)
  exact ⟨_, hf, (mul_div_cancel₀ _ (sub_pos.mpr hab).ne').symm, hcost⟩

end SteklovOdd
