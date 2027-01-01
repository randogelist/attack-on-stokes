import Mathlib

/-! Ordinary Collatz counts. The inclusive convention counts 1 through N. -/
namespace CollatzDeltaOne.CountRoutes
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3*n+1

def reachesOne (n : ℕ) : Prop := ∃ k : ℕ, (step^[k]) n = 1

open scoped Classical in
def count (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter reachesOne).card

def HasDensity (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ)

def apCount (u r n : ℕ) : ℕ :=
  ((range n).filter (fun i => reachesOne (u*i+r))).card

def AllProgressions (δ : ℝ) : Prop :=
  ∀ u r : ℕ, r < u →
    Tendsto (fun n : ℕ => (apCount u r n : ℝ) / n) atTop (𝓝 δ)

theorem ap_le (u r n : ℕ) : apCount u r n ≤ n := by
  unfold apCount
  exact (card_filter_le _ _).trans_eq (card_range n)

theorem reaches_step (x : ℕ) : reachesOne (step x) ↔ reachesOne x := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k+1, by rw [Function.iterate_succ_apply, hk]⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change x = 1 at hk
      subst x
      exact ⟨2, rfl⟩
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      exact ⟨k, hk⟩

theorem reaches_double (x : ℕ) : reachesOne (2*x) ↔ reachesOne x := by
  have hs : step (2*x) = x := by unfold step; split <;> omega
  rw [← reaches_step (2*x), hs]


private theorem zero_misses : ¬ reachesOne 0 := by
  have hz : ∀ t : ℕ, step^[t] 0 = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply, show step 0 = 0 by rfl, ih]
  rintro ⟨t, h⟩
  exact Nat.zero_ne_one ((hz t).symm.trans h)

theorem ap_count_shift (n : ℕ) : apCount 1 0 (n+1) = count n := by
  have hh : (range (n+1)).filter (fun i => reachesOne (1*i+0)) =
      (Icc 1 n).filter reachesOne := by
    ext x
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, mem_Icc, one_mul, add_zero]
    constructor
    · rintro ⟨hu, hr⟩
      have ne : x ≠ 0 := by
        rintro rfl
        exact zero_misses hr
      exact ⟨⟨Nat.pos_of_ne_zero ne, hu⟩, hr⟩
    · exact fun ⟨⟨_, hu⟩, hr⟩ => ⟨hu, hr⟩
  exact congrArg Finset.card hh

theorem inclusive {δ : ℝ} (h : AllProgressions δ) : HasDensity δ := by
  have shift : Tendsto (fun n : ℕ => n+1) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hn.trans (Nat.le_succ n)
  have hs : Tendsto (fun n : ℕ => (count n : ℝ) / ((n : ℝ)+1)) atTop (𝓝 δ) := by
    simpa only [Function.comp_def, ap_count_shift, Nat.cast_add, Nat.cast_one] using
      (h 1 0 (by decide)).comp shift
  have he : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / n) atTop (𝓝 1) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add he)
  have hp := hs.mul ht
  rw [mul_one] at hp
  unfold HasDensity
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp' : 0 < (n : ℝ) + 1 := by positivity
  change (count n : ℝ) / ((n : ℝ)+1) * (1 + (1 : ℝ) / n) = (count n : ℝ) / n
  field_simp [hn'.ne', hp'.ne'] <;> ring

theorem upper {δ : ℝ} (h : AllProgressions δ) : δ ≤ 1 := by
  refine le_of_tendsto (h 1 0 (by decide)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hcard : apCount 1 0 n ≤ n := by
    unfold apCount
    exact (card_filter_le _ _).trans_eq (card_range n)
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
  rw [one_mul]
  exact_mod_cast hcard

end
end CollatzDeltaOne.CountRoutes
