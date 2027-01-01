-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Shade
public import R7Descent.Density.Change
public import R7Descent.Paths.Width

/-! One-step change of variables for the finite weighted population. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime
open scoped Classical

variable {x B M n a P : ℕ}

theorem twice_bounds (x : ℕ) : x ≤ 2 * tmap x ∧ tmap x ≤ 2 * x := by
  unfold tmap
  split <;> omega

noncomputable def observe (B M n P : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range P, weight B M n x * g x

noncomputable def prior (B M n x : ℕ) : ℝ :=
  if Odd x then rho n x * (3 / 2 * (shade B M (tmap x) / (tmap x : ℝ)))
  else rho (n + 1) x * (1 / 2 * (shade B M (tmap x) / (tmap x : ℝ)))

theorem pull {g : ℕ → ℝ} (hg : ∀ x, 3 * P ≤ x → g x = 0) (B M n : ℕ) :
    observe B M (n + 1) (6 * P) g =
      ∑ x ∈ range (6 * P), prior B M n x * g (tmap x) := by
  have hy : ∀ y, Odd y → (0 ≤ tmap y ∧ tmap y < 3 * P ↔ 0 ≤ y ∧ y < 2 * P) := by
    intro y h
    have := (step_back h).2.2
    omega
  have hc := step_interval n _ _ _ _ (fun y => shade B M y / (y : ℝ) * g y) hy
  simp only [mul_zero, Nat.Ico_zero_eq_range, show 2 * (3 * P) = 6 * P by omega] at hc
  unfold observe
  rw [← sum_filter_add_sum_filter_not (range (6 * P)) Odd (fun x => prior B M n x * g (tmap x))]
  conv_rhs => rw [add_comm]
  have hl : ∑ x ∈ range (6 * P), weight B M (n + 1) x * g x =
      ∑ x ∈ range (3 * P), rho (n + 1) x * (shade B M x / (x : ℝ) * g x) := by
    simp only [weight, mul_assoc]
    symm
    refine sum_subset (range_mono (by omega)) fun x _ hx => ?_
    rw [hg x (by rw [mem_range] at hx; omega), mul_zero, mul_zero]
  rw [hl, hc]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
  · intro x hx
    rw [prior, ite_eq_right (mem_filter.mp hx).2]
    ring
  refine Eq.trans (sum_congr rfl ?_) (sum_subset ?_ ?_)
  · intro x hx
    rw [prior, ite_eq_left (mem_filter.mp hx).2]
    ring
  · exact filter_subset_filter Odd (range_mono (by omega))
  · intro x hx hx'
    have ho := (mem_filter.mp hx).2
    have h := (step_back ho).2.2
    have hp : 2 * P ≤ x := by
      by_contra! hlt
      exact hx' (mem_filter.mpr ⟨mem_range.mpr hlt, ho⟩)
    rw [hg _ (by omega), mul_zero]

private theorem prior_factor (h : 0 < x) (B M n : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 1 - r ≤ 1 / (x : ℝ) ∧
      prior B M n x * x = (if Odd x then rho n x else rho (n + 1) x) *
        (r * shade B M (tmap x)) := by
  have xp : (0 : ℝ) < x := by exact_mod_cast h
  have yp : (0 : ℝ) < tmap x := by
    have := (twice_bounds x).1
    exact_mod_cast (show 0 < tmap x by omega)
  by_cases ho : Odd x
  · let r := 3 * (x : ℝ) / (2 * (tmap x : ℝ))
    have he : 3 * (x : ℝ) + 1 = 2 * tmap x := by exact_mod_cast (step_back ho).2.2
    refine ⟨r, by unfold r; positivity, ?_, ?_, ?_⟩
    · exact (div_le_one (by positivity)).mpr (by linarith only [he])
    · have er : 1 - r = 1 / (2 * (tmap x : ℝ)) := by
        unfold r
        rw [← he]
        field_simp
        ring
      rw [er]
      exact one_div_le_one_div_of_le xp (by linarith only [he, xp])
    · rw [prior, ite_eq_left ho, ite_eq_left ho]
      unfold r
      ring
  · have h2 : x = 2 * tmap x := by rw [Nat.odd_iff] at ho; unfold tmap; split <;> omega
    refine ⟨1, by norm_num, le_rfl, by rw [sub_self]; positivity, ?_⟩
    rw [prior, ite_eq_right ho, ite_eq_right ho]
    have he : (x : ℝ) = 2 * tmap x := by exact_mod_cast h2
    conv_lhs => rhs; rw [he]
    field_simp

theorem prior_bound (ha : 0 < a) (hx : a ≤ x) (hb : B ≤ a) (M n : ℕ) :
    |prior B M n x - weight B M (n + 1) x| ≤
      (|rho (n + 1) x - rho n x| + rho (n + 1) x * (1 / (a : ℝ) +
        (if Fault M x then 1 else 0))) / a := by
  have h := ha.trans_le hx
  have hp : (0 : ℝ) < x := by exact_mod_cast h
  obtain ⟨r, hr, hr', he, hv⟩ := prior_factor h B M n
  let u := if Odd x then rho n x else rho (n + 1) x
  let s := shade B M (tmap x)
  have hs := shade_le B M (tmap x)
  have hnn := shade_nn B M (tmap x)
  have c : |u - rho (n + 1) x| ≤ |rho (n + 1) x - rho n x| := by
    unfold u
    split
    · exact (abs_sub_comm ..).le
    · rw [sub_self, abs_zero]; exact abs_nonneg _
  have cs : |r * s - shade B M x| ≤ 1 / (a : ℝ) + (if Fault M x then 1 else 0) := by
    refine (abs_sub_le _ s _).trans (add_le_add ?_ (shade_move (hb.trans hx) M))
    rw [abs_sub_comm, ← one_sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hr') hnn)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hr') hs).trans
      (he.trans (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hx)))
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (abs_nonneg _)) ?_
  rw [← abs_of_nonneg hp.le, ← abs_mul, sub_mul, hv, weight,
    mul_assoc (rho (n + 1) x), div_mul_cancel₀ _ hp.ne']
  change |u * (r * s) - rho (n + 1) x * shade B M x| ≤ _
  rw [show u * (r * s) - rho (n + 1) x * shade B M x =
    (u - rho (n + 1) x) * (r * s) + rho (n + 1) x * (r * s - shade B M x) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hr hnn)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right hr hs).trans hr')).trans c
  · rw [abs_mul, abs_of_nonneg (rho_nn ..)]
    exact mul_le_mul_of_nonneg_left cs (rho_nn ..)

end CollatzLocal.Power
end
