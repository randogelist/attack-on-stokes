import CollatzDeltaOne.CountRoutes.Spine.Parity

/-! Finite Monks counts and the exact relation between three prefixes. -/
namespace CollatzDeltaOne.CountRoutes
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false

theorem monks_hit (i : ℕ) : reachesOne (3*i+2) ↔ reachesOne (2*i+1) := by
  have ho : step (2*i+1) = 2*(3*i+2) := by unfold step; split <;> omega
  rw [← reaches_step (2*i+1), ho, reaches_double]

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

theorem monks_split (n : ℕ) : apCount 3 2 n + count n = count (2*n) := by
  rw [monks_count]
  have h := parity_split (2*n)
  rw [show 2*n/2 = n by omega] at h
  exact h

theorem monks_rate {δ : ℝ} (hd : HasDensity δ) :
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) := by
  unfold HasDensity at hd
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    change k ≤ 2*n
    omega
  have c : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have h := (c.mul (hd.comp h2)).sub hd
  rw [show 2*δ - δ = δ by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : (apCount 3 2 n : ℝ) + (count n : ℝ) = (count (2*n) : ℝ) := by
    exact_mod_cast monks_split n
  change 2 * ((count (2*n) : ℝ) / ((2*n : ℕ) : ℝ)) - (count n : ℝ) / n =
    (apCount 3 2 n : ℝ) / n
  rw [Nat.cast_mul, Nat.cast_ofNat, ← hc]
  field_simp [hp.ne'] <;> ring

end CollatzDeltaOne.CountRoutes
