import CollatzDeltaOne.BitwiseVisits.Spine.Base

/-!
The centered clock is distinct from a pair of strictly supercritical clocks.
Only the two specified all-start limits enter this specialization.
-/
namespace CollatzDeltaOne.BitwiseVisits
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private def withinTime (x t : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ t ∧ step^[k] x = 1

/-- Inclusive positive starts, ordinary clock, including time zero. -/
def through (n t : ℕ) : ℕ :=
  ((Icc 1 n).filter (fun x => withinTime x t)).card

/-- These two all-start specializations of the centered law are assumptions.
Neither includes any count on the progression. -/
def CenteredLaw (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (through n (deadline n + 1) : ℝ) / n) atTop (𝓝 (δ/2)) ∧
  Tendsto (fun n : ℕ => (through (2*n) (deadline n + 2) : ℝ) / (2*n : ℕ))
    atTop (𝓝 (δ/2))

private theorem shift_time {x : ℕ} (hx : x ≠ 1) (t : ℕ) :
    withinTime x (t+1) ↔ withinTime (step x) t := by
  constructor
  · rintro ⟨k, hk, he⟩
    cases k with
    | zero => exact (hx he).elim
    | succ k =>
      rw [Function.iterate_succ_apply] at he
      exact ⟨k, Nat.le_of_succ_le_succ hk, he⟩
  · rintro ⟨k, hk, he⟩
    exact ⟨k+1, Nat.succ_le_succ hk, by rw [Function.iterate_succ_apply, he]⟩

private theorem double_time (x t : ℕ) :
    withinTime (2*x) (t+1) ↔ withinTime x t := by
  have hs : step (2*x) = x := by unfold step; split <;> omega
  rw [shift_time (by omega : 2*x ≠ 1) t, hs]

private theorem odd_time (j t : ℕ) (ht : 1 ≤ t) :
    withinTime (2*j+1) (t+2) ↔ withinTime (3*j+2) t := by
  by_cases hj : j = 0
  · subst j
    exact ⟨fun _ => ⟨1, ht, rfl⟩, fun _ => ⟨0, Nat.zero_le _, rfl⟩⟩
  have hs : step (2*j+1) = 2*(3*j+2) := by unfold step; split <;> omega
  exact (shift_time (by omega : 2*j+1 ≠ 1) (t+1)).trans
    (by rw [hs]; exact double_time (3*j+2) t)

private theorem eventually_deadline : ∀ᶠ n : ℕ in atTop, 1 ≤ deadline n := by
  let c : ℝ := 3 / Real.log (4/3)
  have hc : 0 < c := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop (1/c))] with n hn
  apply Nat.le_floor
  rw [Nat.cast_one]
  change 1 ≤ c * Real.log (n : ℝ)
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp hn

/-- The extra time needed by the progression term at j = 0 is essential. -/
theorem through_eq (n : ℕ) (ht : 1 ≤ deadline n) :
    through (2*n) (deadline n + 2) = through n (deadline n + 1) + hits n := by
  let t := deadline n
  let e := (Icc 1 n).filter (fun x => withinTime x (t+1))
  let o := (range n).filter (fun j => withinTime (3*j+2) t)
  let f : ℕ → ℕ := fun x => 2*x
  let g : ℕ → ℕ := fun j => 2*j+1
  have hf : Function.Injective f := by
    intro x y he
    change 2*x = 2*y at he
    omega
  have hg : Function.Injective g := by
    intro x y he
    change 2*x+1 = 2*y+1 at he
    omega
  have hd : Disjoint (e.image f) (o.image g) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, _, he⟩ := mem_image.mp hz'
    change 2*j+1 = 2*x at he
    omega
  have heq : (Icc 1 (2*n)).filter (fun x => withinTime x (t+2)) =
      e.image f ∪ o.image g := by
    ext z
    rw [mem_filter, mem_Icc, mem_union]
    constructor
    · rintro ⟨⟨hl, hu⟩, hz⟩
      by_cases hp : z % 2 = 0
      · have he : 2*(z/2) = z := by omega
        left
        refine mem_image.mpr ⟨z/2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, he⟩
        apply (double_time (z/2) (t+1)).mp
        rwa [he]
      · have he : 2*(z/2)+1 = z := by omega
        right
        refine mem_image.mpr ⟨z/2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, he⟩
        apply (odd_time (z/2) t ht).mp
        rwa [he]
    · rintro (hz | hz)
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        obtain ⟨hi, hh⟩ := mem_filter.mp hx
        obtain ⟨hl, hu⟩ := mem_Icc.mp hi
        exact ⟨⟨by change 1 ≤ 2*x; omega, by change 2*x ≤ 2*n; omega⟩,
          (double_time x (t+1)).mpr hh⟩
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
        obtain ⟨hi, hh⟩ := mem_filter.mp hj
        have hu := mem_range.mp hi
        exact ⟨⟨by change 1 ≤ 2*j+1; omega, by change 2*j+1 ≤ 2*n; omega⟩,
          (odd_time j t ht).mpr hh⟩
  -- The filters use different DecidablePred instances. Compare membership.
  have ho : o.card = hits n := by
    unfold hits
    apply congrArg Finset.card
    ext j
    simp only [o, mem_filter]
    rfl
  change ((Icc 1 (2*n)).filter (fun x => withinTime x (t+2))).card = e.card + hits n
  rw [heq, card_union_of_disjoint hd, card_image_of_injective e hf,
    card_image_of_injective o hg, ho]

theorem hits_limit {δ : ℝ} (h : CenteredLaw δ) :
    Tendsto (fun n : ℕ => (hits n : ℝ) / n) atTop (𝓝 (δ/2)) := by
  have hs := ((tendsto_const_nhds (x := (2 : ℝ))).mul h.2).sub h.1
  rw [show 2 * (δ/2) - δ/2 = δ/2 by ring] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_deadline, eventually_gt_atTop (0 : ℕ)] with n ht hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change 2 * ((through (2*n) (deadline n + 2) : ℝ) / (2*n : ℕ)) -
    (through n (deadline n + 1) : ℝ) / n = (hits n : ℝ) / n
  rw [through_eq n ht, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hn'.ne'] <;> ring

end
end CollatzDeltaOne.BitwiseVisits
