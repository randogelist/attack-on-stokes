import URHStrong.Spine.Rounding
import URHStrong.Spine.Harmonic

/-! Common bounds on the raw form. The signed coefficients enter the
exact equality. Absolute values are used only after summing the kernel. -/

set_option autoImplicit false
noncomputable section
namespace URHStrong.Moments
open Finset
open URHConditional (Code)

variable {m : ℕ}

theorem raw_eq (v : Fin m → ℚ) (c : Code) :
    F v (raw c m) =
      (c.bias : ℝ) * F v (fun i => (URHConditional.harmonic (6+i) : ℝ)) +
        (c.pole : ℝ) * pole v -
        ∑ r ∈ Icc 2 m, (scaled c m r / (r:ℝ)^6) * B v (1/(r:ℝ)) := by
  have he : raw c m = fun i =>
      ((c.bias:ℝ) * (URHConditional.harmonic (6+i) : ℝ) +
        (c.pole:ℝ) * (1 / (5+(i:ℝ)))) -
        ∑ r ∈ Icc 2 m, (scaled c m r / (r:ℝ)^6) * (1/(r:ℝ))^i := by
    funext i
    unfold raw
    rw [mul_one_div]
    apply congrArg (fun z : ℝ => (c.bias:ℝ) * (URHConditional.harmonic (6+i) : ℝ) +
      (c.pole:ℝ) / (5+(i:ℝ)) - z)
    refine sum_congr rfl fun r hr => ?_
    have hr' : (0:ℝ) < r := by
      exact_mod_cast (show 0 < r by have := (mem_Icc.mp hr).1; omega)
    rw [pow_add, div_pow, one_pow]
    field_simp <;> ring
  rw [he, F_sub, F_add, F_mul, F_mul,
    F_sum v (Icc 2 m) (fun r i => (scaled c m r / (r:ℝ)^6) * (1/(r:ℝ))^i)]
  unfold pole
  simp_rw [F_mul, B_eq]

theorem raw_lower (v : Fin m → ℚ) (c : Code) (M : ℝ) (f : ℕ → ℝ)
    (hp : |pole v| ≤ M)
    (hb : ∀ r ∈ Icc 2 m, |B v (1/(r:ℝ))| / (r:ℝ)^6 ≤ f r) :
    (c.bias : ℝ) * (W v / 2) - (c.pole : ℝ) * M -
      (∑ r ∈ Icc 2 m, (digitSize c m r : ℝ) * f r) ≤ F v (raw c m) := by
  rw [raw_eq]
  apply sub_le_sub
  · have h₁ := mul_le_mul_of_nonneg_left (harmonic_lower v) (Nat.cast_nonneg (α := ℝ) c.bias)
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 (Nat.cast_nonneg (α := ℝ) c.pole)
    linarith only [h₁, h₂]
  · refine sum_le_sum fun r hr => ?_
    apply (le_abs_self _).trans
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)^6), scaled_abs]
    have hn : 0 ≤ (digitSize c m r : ℝ) := by rw [← scaled_abs]; exact abs_nonneg _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb r hr) hn)
    all_goals ring

theorem on_half {u x : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (1/2))
    (hx : x ∈ Set.Icc (0:ℝ) 1) : u*x ∈ Set.Icc (0:ℝ) (1/2) :=
  ⟨mul_nonneg hu.1 hx.1,
    (mul_le_of_le_one_right hu.1 hx.2).trans hu.2⟩

theorem reciprocal_half (r : ℕ) (hr : 2 ≤ r) :
    1/(r:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hr'⟩

theorem B_coarse (v : Fin m → ℚ) (r : ℕ) (hr : 2 ≤ r) :
    |B v (1/(r:ℝ))| / (r:ℝ)^6 ≤ (1/(Nat.sqrt r : ℝ)) * W v := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hs : (0:ℝ) < Nat.sqrt r := by
    exact_mod_cast (show 0 < Nat.sqrt r from Nat.sqrt_pos.mpr (by omega))
  have hs2 : (Nat.sqrt r : ℝ)^2 ≤ (r:ℝ) := by exact_mod_cast Nat.sqrt_le' r
  have hw := W_nn v
  have hu := reciprocal_half r hr
  have hb := B_sq v hu.1 (hu.2.trans (by norm_num))
  rw [div_pow, one_pow, one_div, inv_mul_eq_div] at hb
  have hb' := (div_le_iff₀ (by positivity : (0:ℝ) < (r:ℝ)^11)).mp hb
  rw [one_div (Nat.sqrt r : ℝ), inv_mul_eq_div,
    div_le_div_iff₀ (by positivity : 0 < (r:ℝ)^6) hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_abs]
  calc
    _ ≤ (W v ^ 2 * (r:ℝ)^11) * (r:ℝ) :=
      mul_le_mul hb' hs2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

end URHStrong.Moments
end
