import CollatzDeltaOne.main

/-!
The explicit constant can be recovered from a single site.
We count all words with j odd steps and length in [j,16j].
This includes every word stopped at the j-th odd step in that window.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single
open Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1300000

def fiber (t y : ℕ) :=
  (Icc 1 (y * 2^t)).filter fun x => CollatzAP.orbit t x = y

def part (t j y : ℕ) : ℝ :=
  ∑ x ∈ (fiber t y).filter (fun x => Inverse.odds t x = j), Inverse.factor t x

def band (j y : ℕ) : ℝ := ∑ t ∈ Icc j (16*j), part t j y

theorem part_nonneg (t j y : ℕ) : 0 ≤ part t j y :=
  sum_nonneg fun _ _ => Inverse.factor_nonneg _ _

theorem disjoint_count (s : Finset ℕ) (t y : ℕ) :
    (∑ j ∈ s, part t j y) ≤ Inverse.atNode t y := by
  simp only [part, sum_filter]
  rw [sum_comm]
  change _ ≤ ∑ x ∈ fiber t y, Inverse.factor t x
  refine sum_le_sum ?_
  intro x _
  by_cases hx : Inverse.odds t x ∈ s
  · simp [hx]
  · simpa [hx] using Inverse.factor_nonneg t x

private theorem average (R y : ℕ)
    (hb : ∀ j ∈ Ioc R (2*R), 1/20 ≤ band j y) :
    (R:ℝ)/20 ≤ ∑ t ∈ Ioc R (32*R), Inverse.atNode t y := by
  calc
    _ = ∑ _j ∈ Ioc R (2*R), (1:ℝ)/20 := by
      rw [sum_const, Nat.card_Ioc, show 2*R-R=R by omega, nsmul_eq_mul]
      ring
    _ ≤ ∑ j ∈ Ioc R (2*R), ∑ t ∈ Ioc R (32*R), part t j y := by
      refine sum_le_sum ?_
      intro j hj
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
      refine (hb j hj).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
      · intro t ht
        obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
        exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · exact fun _ _ _ => part_nonneg _ _ _
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun t _ => disjoint_count _ _ _

theorem extract (R y : ℕ) (hR : 0 < R)
    (hb : ∀ j ∈ Ioc R (2*R), 1/20 ≤ band j y) :
    ∃ t : ℕ, R < t ∧ 1/640 ≤ Inverse.atNode t y := by
  have he : (Ioc R (32*R)).Nonempty :=
    ⟨R+1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have hc : (∑ _t ∈ Ioc R (32*R), (1:ℝ)/640) ≤ (R:ℝ)/20 := by
    rw [sum_const, Nat.card_Ioc, show 32*R-R=31*R by omega, nsmul_eq_mul]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) R]
  obtain ⟨t,ht,hh⟩ := exists_le_of_sum_le he (hc.trans (average R y hb))
  exact ⟨t,(mem_Ioc.mp ht).1,hh⟩

private theorem combine {w f v : ℝ} (hw : 0 ≤ w)
    (hf : 64*w ≤ f) (hv : 1/640 ≤ v) : 99/1000*w ≤ f*v := by
  have hv' : 0 ≤ v := by linarith only [hv]
  exact le_trans (by linarith only [hw] : 99/1000*w ≤ 64*w*(1/640))
    (mul_le_mul hf hv (by norm_num) (by linarith only [hw,hf]))

theorem cofinal_one {s y : ℕ} (hy : y ∈ Inverse.layer s)
    (hf : 64*weight ≤ Inverse.factor s y)
    (hb : ∀ᶠ j : ℕ in atTop, 1/20 ≤ band j y) : CofinalWeight := by
  intro ε he
  apply frequently_atTop.2
  intro N
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hb
  obtain ⟨t,ht,hv⟩ := extract (N+J+1) y (by omega) (by
    intro j hj
    have := (mem_Ioc.mp hj).1
    exact hJ j (by omega))
  refine ⟨s+t, by omega, (sub_le_self kappa he.le).trans ?_⟩
  refine (combine weight_pos.le hf hv).trans ?_
  rw [Inverse.cut]
  refine single_le_sum (f := fun z => Inverse.factor s z * Inverse.atNode t z) ?_ hy
  intro z _
  apply mul_nonneg (Inverse.factor_nonneg s z)
  unfold Inverse.atNode
  exact sum_nonneg fun _ _ => Inverse.factor_nonneg _ _

end CollatzDeltaOne.Positive.Single
end
