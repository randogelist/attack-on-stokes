import TheEndOfRH.GL2LitSym.main

/-!
The one-scale Riesz estimate and the native dyadic rows.

The independent analytic input uses one untruncated coefficient sequence,
one residue function and all sufficiently large integer cutoffs Y.
The two scales, the residue multiplier and the geometric error in Expansions
are derived here. No zero-divisor or temperedness hypothesis is needed.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.GoodGrid Filter
open scoped NumberField Classical BigOperators

universe u
variable {K : Type u} [Field K] [NumberField K]

/-- For the incomplete self-pair use its Dirichlet coefficients for series,
its value at −t for V and its residue at 1 times B_p(1+t) for mainTerm t.
The coefficient agreement is restricted to the native cutoff. -/
structure OneScale (F : CuspEigen K) (V : ℝ → ℝ) where
  series : ℕ → ℝ
  agree : ∀ n j : ℕ, 1 ≤ j → j ≤ cutoff n → coeff F n j = series j
  mainTerm : ℝ → ℝ
  bound : ℝ
  nonneg : 0 ≤ bound
  expansion : ∀ᶠ Y : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (1/4),
    ∃ e : ℝ, riesz (smoothing K) Y series t =
      mainTerm t * (Y : ℝ)^(1+t) + V t + e ∧ |e| ≤ bound / Real.sqrt (Y : ℝ)

variable {F : CuspEigen K} {V : ℝ → ℝ}

theorem OneScale.riesz_eq (R : OneScale F V) {n Y : ℕ} (hY : Y ≤ cutoff n) (t : ℝ) :
    riesz (smoothing K) Y (coeff F n) t = riesz (smoothing K) Y R.series t := by
  unfold riesz
  refine Finset.sum_congr rfl ?_
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
  rw [R.agree n j hj₁ (hj₂.trans hY)]

private theorem sqrt_dyadic (n : ℕ) :
    Real.sqrt ((2^n : ℕ) : ℝ) = (Real.sqrt 2)^n := by
  push_cast
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem dyadic_error_rate :
    1 / Real.sqrt 2 < (3 : ℝ) / 4 := by
  have h : (4 : ℝ) / 3 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
  linarith only [h]

private theorem dyadic_multiplier {t : ℝ} (ht : t ≤ 1/4) :
    |(2 : ℝ)^(1+t)| ≤ 4 := by
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)^(1+t))]
  calc
    (2 : ℝ)^(1+t) ≤ (2 : ℝ)^(2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ht])
    _ = 4 := by rw [Real.rpow_two]; norm_num

/-- All sufficiently large cutoffs include both Y=2^n and 2Y. The error
for the second row is no larger than the first bound, so 5C suffices. -/
theorem OneScale.expansions (R : OneScale F V) : Expansions F V := by
  refine ⟨5 * R.bound, 1 / Real.sqrt 2, mul_nonneg (by norm_num) R.nonneg,
    by positivity, dyadic_error_rate, ?_⟩
  obtain ⟨Y₀, hY⟩ := eventually_atTop.mp R.expansion
  have hlarge : ∀ᶠ n : ℕ in atTop, Y₀ ≤ 2^n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).eventually
      (eventually_ge_atTop Y₀)
  filter_upwards [hlarge] with n hn
  intro t ht
  have hcut : (2 : ℕ)^n ≤ cutoff n :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ n)
  obtain ⟨e₁, h₁, he₁⟩ := hY _ hn t ht
  obtain ⟨e₂, h₂, he₂⟩ := hY _ (hn.trans hcut) t ht
  let b := R.mainTerm t * ((2^n : ℕ) : ℝ)^(1+t)
  refine ⟨b, e₁, e₂, ?_, ?_, ?_⟩
  · rw [R.riesz_eq hcut t]
    exact h₁
  · have hcast : (cutoff n : ℝ) = ((2^n : ℕ) : ℝ) * 2 := by
      unfold cutoff
      rw [pow_succ, Nat.cast_mul]
      norm_num
    have hscale : R.mainTerm t * (cutoff n : ℝ)^(1+t) = (2 : ℝ)^(1+t) * b := by
      rw [hcast, Real.mul_rpow (by positivity) (by norm_num)]
      dsimp [b]
      ring
    rw [R.riesz_eq (n := n) le_rfl t, h₂, hscale]
  · have he₂' : |e₂| ≤ R.bound / Real.sqrt ((2^n : ℕ) : ℝ) := by
      refine he₂.trans (div_le_div_of_nonneg_left R.nonneg (by positivity) ?_)
      exact Real.sqrt_le_sqrt (by exact_mod_cast hcut)
    have hrate : R.bound / Real.sqrt ((2^n : ℕ) : ℝ) =
        R.bound * (1 / Real.sqrt 2)^n := by
      rw [sqrt_dyadic, div_pow, one_pow, ← mul_div_assoc, mul_one]
    rw [hrate] at he₁ he₂'
    rw [abs_mul]
    calc
      _ ≤ 4 * (R.bound * (1 / Real.sqrt 2)^n) + R.bound * (1 / Real.sqrt 2)^n :=
        add_le_add (mul_le_mul (dyadic_multiplier ht.2) he₁ (abs_nonneg _)
          (by norm_num)) he₂'
      _ = _ := by ring

end R07GL2.LitSym
end
