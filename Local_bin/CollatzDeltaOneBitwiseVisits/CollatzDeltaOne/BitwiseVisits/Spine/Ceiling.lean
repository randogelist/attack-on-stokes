import CollatzDeltaOne.BitwiseVisits.Spine.Base
import R7Descent.Times.Bottom

namespace CollatzDeltaOne.BitwiseVisits
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false


/-- The extra input is Banthia's basin_one theorem. Using uniqueness
of the progression limit avoids a second count for the ceiling two. -/
theorem universal_of_lane
    (h : Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 1)) :
    ∀ x : ℕ, 0 < x → reachesOne x := by
  obtain ⟨p,hp⟩ := CollatzLocal.Descent.stable_density CollatzLocal.Descent.stable_settles
  have lane : Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 p) := by
    have he : CollatzLocal.Descent.Settles = reachesOne := rfl
    simpa only [he, apCount] using
      CollatzLocal.Descent.lanes CollatzLocal.Descent.stable_settles hp 3 2 (by decide)
  have heq : p = 1 := tendsto_nhds_unique lane h
  subst p
  exact CollatzLocal.Pace.basin_one hp

/-- On the common progression law, density one and universal convergence
are equivalent. A vanishing deficit still needs proof. -/
theorem one_iff_universal {δ : ℝ} (h : AllProgressions δ) :
    δ = 1 ↔ ∀ x : ℕ, 0 < x → reachesOne x := by
  have hp := h 3 2 (by decide)
  constructor
  · intro hd
    rw [hd] at hp
    exact universal_of_lane hp
  · intro hu
    have hc : ∀ n : ℕ, apCount 3 2 n = n := by
      intro n
      have he : (range n).filter (fun i => reachesOne (3*i+2)) = range n := by
        ext i
        rw [mem_filter]
        exact ⟨fun hi => hi.1, fun hi => ⟨hi, hu (3*i+2) (by omega)⟩⟩
      unfold apCount
      rw [he, card_range]
    have ht : Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 1) := by
      refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      change 1 = (apCount 3 2 n : ℝ) / n
      rw [hc, div_self hn'.ne']
    exact tendsto_nhds_unique hp ht

end CollatzDeltaOne.BitwiseVisits
