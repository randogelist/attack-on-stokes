import CollatzDeltaOne.Positive.Single.Spine.Average

/-!
Numerical part of the one-site proof. The remaining paper inputs appear
in the type of main. This is separate from unconditional qualitative
positivity. Neither density one nor an equality of suffixes is used.
-/
namespace CollatzDeltaOne.Positive.Single
open Filter
set_option autoImplicit false

theorem band_floor {g b e u v : ℝ} (hg : 91/1000 ≤ g)
    (h₁ : Reserve.Comparison g b e) (h₂ : Reserve.Comparison (2*b-u) b e)
    (ht : u ≤ v + 1/256) : 1/20 ≤ v := by
  linarith only [hg, Reserve.comparison_linear h₁, Reserve.comparison_linear h₂, ht]

theorem tail_arithmetic (j : ℕ) (hj : 2 ≤ j) :
    (6 * (3/4:ℝ)^16)^j ≤ 1/256 := by
  calc
    _ ≤ (1/16:ℝ)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (1/16:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    _ = _ := by norm_num

/-- Use one heavy predecessor. The comparison bounds are the two
signs of NC113 at that site. The last inequality accounts for the
words whose j-th odd move occurs after 16j. -/
theorem main {s y : ℕ} (hy : y ∈ Inverse.layer s)
    (hf : 64 * weight ≤ Inverse.factor s y)
    (g : ℕ → ℝ) (b e : ℝ)
    (hg : 91/1000 ≤ g Q)
    (h₁ : Reserve.Comparison (g Q) b e)
    (h₂ : ∀ᶠ j in atTop, Reserve.Comparison (2*b-g j) b e)
    (ht : ∀ᶠ j in atTop, g j ≤ band j y + (6*(3/4:ℝ)^16)^j) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  apply of_cofinal_weight
  apply cofinal_one hy hf
  filter_upwards [h₂,ht,eventually_ge_atTop (2:ℕ)] with j h₂j htj hj
  exact band_floor hg h₁ h₂j (htj.trans (add_le_add le_rfl (tail_arithmetic j hj)))

#print axioms CollatzDeltaOne.Positive.Single.main
end CollatzDeltaOne.Positive.Single
