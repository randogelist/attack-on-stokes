import CollatzDeltaOne.Spine.Crossing
import CollatzDeltaOne.Spine.Constants
import CollatzDeltaOne.Spine.Limit

/-!
The choice b = floor(3 exp(x) / 2) gives the upper shift exactly.
The lower shift is also exact after division by three. The central
cutoff can lose at most the last integer. Its weight tends to zero.
-/
namespace CollatzDeltaOne
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def Hlog (x : ℝ) : ℝ := reciprocal ⌊Real.exp x⌋₊
noncomputable def centered (d x : ℝ) : ℝ := Hlog x - d * max x 0

private theorem next_weight (n : ℕ) :
    |reciprocal (n+1) - reciprocal n| ≤ ((↑(n+1 : ℕ)) : ℝ)⁻¹ := by
  by_cases hh : hit (n+1)
  · have hs : Inverse.hits (n+1) = insert (n+1) (Inverse.hits n) := by
      ext k
      rw [mem_hits, Finset.mem_insert, mem_hits]
      constructor
      · rintro ⟨hl,ht⟩
        rcases lt_or_eq_of_le hl with h | h
        · exact Or.inr ⟨by omega,ht⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hl,ht⟩)
        · exact ⟨le_rfl,hh⟩
        · exact ⟨by omega,ht⟩
    have hn : n+1 ∉ Inverse.hits n := fun h =>
      (Nat.not_succ_le_self n) ((mem_hits _ _).mp h).1
    unfold reciprocal
    rw [hs, Finset.sum_insert hn, add_sub_cancel_right]
    exact (abs_of_nonneg (by positivity : 0 ≤ ((↑(n+1 : ℕ)) : ℝ)⁻¹)).le
  · have hs : Inverse.hits (n+1) = Inverse.hits n := by
      ext k
      rw [mem_hits, mem_hits]
      constructor
      · rintro ⟨hl,ht⟩
        have hne : k ≠ n+1 := fun h => hh (h ▸ ht)
        exact ⟨by omega,ht⟩
      · rintro ⟨hl,ht⟩
        exact ⟨by omega,ht⟩
    unfold reciprocal
    rw [hs, sub_self, abs_zero]
    positivity

private theorem floor_cross {r : ℝ} (hr : 0 ≤ r) {b : ℕ}
    (hb : b = ⌊3*r/2⌋₊) :
    b/3 = ⌊r/2⌋₊ ∧ 2*b/3 ≤ ⌊r⌋₊ ∧ ⌊r⌋₊ ≤ 2*b/3 + 1 := by
  have hl : (b : ℝ) ≤ 3*r/2 := by rw [hb]; exact Nat.floor_le (by positivity)
  have hu : 3*r/2 < (b : ℝ)+1 := by rw [hb]; exact Nat.lt_floor_add_one _
  refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · have h : 3*((b/3 : ℕ) : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast (show 3*(b/3) ≤ b by omega)
    exact Nat.le_floor (by linarith only [h,hl] : ((b/3 : ℕ) : ℝ) ≤ r/2)
  · have h := Nat.floor_le (by positivity : 0 ≤ r/2)
    have h' : 3 * ⌊r/2⌋₊ ≤ b := by
      rw [hb]
      apply Nat.le_floor
      push_cast
      linarith only [h]
    omega
  · have h : 3*((2*b/3 : ℕ) : ℝ) ≤ 2*(b : ℝ) := by
      exact_mod_cast (show 3*(2*b/3) ≤ 2*b by omega)
    exact Nat.le_floor (by linarith only [h,hl] : ((2*b/3 : ℕ) : ℝ) ≤ r)
  · have h : 2*(b : ℝ) ≤ 3*((2*b/3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show 2*b ≤ 3*(2*b/3) + 2 by omega)
    have h' : (⌊r⌋₊ : ℝ) < ((2*b/3 : ℕ) : ℝ) + 2 := by
      linarith only [h,hu,Nat.floor_le hr]
    have h'' : ⌊r⌋₊ < 2*b/3+2 := by exact_mod_cast h'
    omega

private theorem shifted_floor (x : ℝ) :
    ⌊Real.exp (x + Real.log (3/2))⌋₊ = ⌊3 * Real.exp x / 2⌋₊ := by
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3/2),
    show Real.exp x * (3/2) = 3 * Real.exp x / 2 by ring]

private theorem harmonic_error (x : ℝ) :
    |(Hlog x - (Hlog (x - Real.log 2) + Hlog (x + Real.log (3/2))) / 2) -
      Inverse.signed ⌊Real.exp (x + Real.log (3/2))⌋₊| ≤ (⌊Real.exp x⌋₊ : ℝ)⁻¹ := by
  let b := ⌊Real.exp (x + Real.log (3/2))⌋₊
  obtain ⟨hd,hl,hu⟩ := floor_cross (Real.exp_pos x).le (b := b) (shifted_floor x)
  have hm : Hlog (x - Real.log 2) = reciprocal (b/3) := by
    rw [Hlog, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), hd]
  rw [hm, signed_crossing_all]
  change |(reciprocal ⌊Real.exp x⌋₊ - (reciprocal (b/3) + reciprocal b) / 2) -
    (reciprocal (2*b/3) - reciprocal (b/3)/2 - reciprocal b/2)| ≤ _
  rw [show (reciprocal ⌊Real.exp x⌋₊ - (reciprocal (b/3) + reciprocal b) / 2) -
    (reciprocal (2*b/3) - reciprocal (b/3)/2 - reciprocal b/2) =
    reciprocal ⌊Real.exp x⌋₊ - reciprocal (2*b/3) by ring]
  rcases (show ⌊Real.exp x⌋₊ = 2*b/3 ∨ ⌊Real.exp x⌋₊ = 2*b/3+1 by omega) with he | he
  · rw [he, sub_self, abs_zero]
    positivity
  · rw [he]
    exact next_weight _

private theorem center_drift (A : ℝ) :
    A / drift * (Real.log 2 - Real.log (3/2)) / 2 = A := by
  have he : (Real.log 2 - Real.log (3/2)) / 2 = drift := by
    unfold drift
    rw [← Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3/2 : ℝ) ≠ 0),
      show (2 : ℝ)/(3/2) = 4/3 by norm_num]
  rw [mul_div_assoc, he, div_mul_cancel₀ _ drift_pos.ne']

theorem approximate {A : ℝ} (h : Tendsto Inverse.signed atTop (𝓝 A)) :
    Limit.ApproxAverage (centered (A / drift)) (Real.log 2) (Real.log (3/2)) := by
  have hb : Tendsto (fun x : ℝ => ⌊Real.exp (x + Real.log (3/2))⌋₊) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop ((N : ℝ) - Real.log (3/2))] with x hx
    apply Nat.le_floor
    linarith only [hx, Real.add_one_le_exp (x + Real.log (3/2))]
  have hf : Tendsto (fun x : ℝ => (⌊Real.exp x⌋₊ : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    filter_upwards [eventually_ge_atTop R] with x hx
    linarith only [hx, Real.add_one_le_exp x, Nat.lt_floor_add_one (Real.exp x)]
  have he : Tendsto (fun x : ℝ => (⌊Real.exp x⌋₊ : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hf
  unfold Limit.ApproxAverage
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_ge_atTop (Real.log 2), he.eventually
    (gt_mem_nhds (half_pos hε)), (Metric.tendsto_nhds.mp (h.comp hb)) (ε/2)
    (half_pos hε)] with x hx he' hs
  have hx' : 0 ≤ x := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le.trans hx
  have hx'' : 0 ≤ x + Real.log (3/2) :=
    add_nonneg hx' (Real.log_pos (by norm_num : (1:ℝ) < 3/2)).le
  have h₁ := abs_lt.mp ((harmonic_error x).trans_lt he')
  simp only [Function.comp_apply, Real.dist_eq] at hs
  have h₂ := abs_lt.mp hs
  simp only [Real.dist_eq, sub_zero, centered, max_eq_left hx',
    max_eq_left (sub_nonneg.mpr hx), max_eq_left hx'']
  apply abs_lt.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,center_drift A]

end CollatzDeltaOne
