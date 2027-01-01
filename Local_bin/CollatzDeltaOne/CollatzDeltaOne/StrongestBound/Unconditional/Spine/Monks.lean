import CollatzDeltaOne.StrongestBound.Unconditional.Spine.Amplification

/-! Finite Monks counts and the exact relation between three prefixes. -/
namespace CollatzDeltaOne.StrongestBound.Unconditional
open Finset
open scoped Classical
set_option autoImplicit false

theorem monks_hit (i : ℕ) : reachesOne (3*i+2) ↔ reachesOne (2*i+1) := by
  have ho : step (2*i+1) = 2*(3*i+2) := by unfold step; split <;> omega
  have he : step (2*(3*i+2)) = 3*i+2 := by unfold step; split <;> omega
  rw [← reaches_step (2*i+1), ho, ← reaches_step (2*(3*i+2)), he]

theorem monks_count (n : ℕ) : apCount 3 2 n = (odds (2*n)).card := by
  let s := (range n).filter (fun i => reachesOne (3*i+2))
  let f : ℕ → ℕ := fun i => 2*i+1
  have hf : Function.Injective f := by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega
  have hs : s.image f = odds (2*n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hb, hr⟩ := mem_filter.mp hi
      have hu := mem_range.mp hb
      change 2*i+1 ∈ odds (2*n)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨i, rfl⟩,
        (monks_hit i).mp hr⟩
    · intro hx
      obtain ⟨hb, ⟨i, rfl⟩, hr⟩ := mem_filter.mp hx
      have hu := (mem_Icc.mp hb).2
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega),
        (monks_hit i).mpr hr⟩, rfl⟩
  change s.card = (odds (2*n)).card
  rw [← hs, card_image_of_injective s hf]

theorem finite_monks {K : ℕ} (hk : 9 ≤ K) (h : IntervalBound K) (n : ℕ) (hn : 1 ≤ n) :
    3 * (2*n+1) ≤ 2 * (K * apCount 3 2 n) := by
  rw [monks_count]
  exact finite_odds hk h (2*n) (by omega)

theorem monks_split (n : ℕ) : apCount 3 2 n + count n = count (2*n) := by
  rw [monks_count]
  have h := parity_split (2*n)
  rw [show 2*n/2 = n by omega] at h
  exact h

end CollatzDeltaOne.StrongestBound.Unconditional
