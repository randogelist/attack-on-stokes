import CollatzReciprocal20.Spine.Progressions

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP
open scoped Classical

private theorem sum_one_to (Y : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range Y, f (i+1)) = ∑ n ∈ Icc 1 Y, f n := by
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ k _ he
    omega
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intro _ _
    rfl

theorem hits_count (j Y : ℕ) (g p : ℕ → Prop) :
    hits (depth j) g p Y = ((sample j Y g).filter p).card := by
  unfold hits
  rw [sum_one_to Y (fun a => if p a then bit (g (orbit (depth j) a)) else 0)]
  have he : ((sample j Y g).filter p).card =
      ∑ _n ∈ (sample j Y g).filter p, (1:ℕ) := by simp
  rw [he, sum_filter, sample, sum_filter]
  apply sum_congr rfl
  intro n _
  unfold bit
  split_ifs <;> rfl

theorem period_budget {j Y : ℕ} (hj : 64 ≤ j) (hY : lowCut j ≤ Y) :
    14 * precision j * period (depth j) ≤ Y := by
  have hh : 42 ≤ threshold j := by
    refine le_trans (by decide : 42 ≤ (2:ℕ)^6) ?_
    unfold threshold
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = precision j * (2^depth j * 42) := by unfold period; ring
    _ ≤ precision j * (2^depth j * threshold j) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    _ ≤ Y := initial_cost hj hY

theorem residue_of_lifts (mix : DyadicLifts) : ResidueEstimate := by
  obtain ⟨J,hJ⟩ := mix
  refine ⟨max J 64, ?_⟩
  intro j hj Y hY g
  obtain ⟨ha,hb⟩ := max_le_iff.mp hj
  have h := hits_of_lifts (hJ j ha) (period_budget hb hY) g
  rw [hits_count, hits_count] at h
  have he : (sample j Y g).filter allStarts = sample j Y g := by
    ext x
    simp [allStarts]
  rw [he] at h
  have htwo : (sample j Y g).filter classTwo = two (sample j Y g) := by
    ext x
    simp [classTwo,two]
  rw [htwo] at h
  exact h

end CollatzRS20
