import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHShift
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWaveSign
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHTailBridge

/-!
# An unconditional analytic test excludes the two-wave models

Even the limit zero of the unweighted differences is enough. An eventual
alternating discrepancy becomes an entirely positive row after a shift.
Its first term gives a fixed positive lower bound at every order.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter Anchored OZDIAsym.OddDensity
open scoped Topology

private theorem signed_delta (x : ℕ → ℝ) (s : ℝ) (k : ℕ) :
    s * (delta (fun j => (x j : ℂ)) k).re =
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (s * ((-1:ℝ)^j * x j)) := by
  have he : delta (fun j => (x j : ℂ)) k =
      ((∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (-1:ℝ)^j * x j : ℝ) : ℂ) := by
    unfold delta
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  rw [he, Complex.ofReal_re, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem signed_not_zero {x : ℕ → ℝ} {s : ℝ}
    (h : ∀ j, 0 < s * ((-1:ℝ)^j * x j)) :
    ¬ Vanishing (fun j => (x j : ℂ)) := by
  intro hv
  have h₀ : 0 < s * x 0 := by simpa using h 0
  have ht : Tendsto (fun k => s * (delta (fun j => (x j : ℂ)) k).re) atTop (𝓝 0) := by
    unfold Vanishing at hv
    simpa only [Function.comp_def, Complex.zero_re, mul_zero] using
      (Complex.continuous_re.tendsto 0 |>.comp hv).const_mul s
  apply h₀.not_ge
  refine ge_of_tendsto' ht ?_
  intro k
  rw [signed_delta, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
  apply le_add_of_nonneg_left
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (h _).le

theorem alternating_obstruction {x : ℕ → ℝ}
    (h : ∃ s : ℝ, ∀ᶠ j : ℕ in atTop, 0 < s * ((-1:ℝ)^j * x j)) :
    ¬ Vanishing (fun j => (x j : ℂ)) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨l,hl⟩ := eventually_atTop.mp hs
  intro hv
  refine signed_not_zero (x := fun j => x (l+j)) (s := s * (-1:ℝ)^l) ?_ (hv.shift l)
  intro j
  have hh := hl (l+j) (Nat.le_add_right _ _)
  rw [pow_add] at hh
  simpa only [mul_assoc] using hh

def reciprocalRow (y : ℕ → ℝ) (j : ℕ) : ℂ := (((1 + y j)⁻¹ : ℝ) : ℂ)

theorem true_row : reciprocalRow centered = samples riemannZeta := by
  funext j
  have he : ((2*j+3 : ℕ) : ℂ) = 3 + 2 * (j:ℂ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, add_comm]
  rw [reciprocalRow, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one,
    centered_eq, he, samples]
  congr 1
  ring

theorem alternating_reciprocal {y : ℕ → ℝ} (hy : ∀ j, 0 < 1 + y j)
    (h : ∃ s : ℝ, ∀ᶠ j : ℕ in atTop, 0 < s * ((-1:ℝ)^j * (y j - centered j))) :
    ¬ Vanishing (reciprocalRow y) := by
  intro hv
  have ht : Vanishing (reciprocalRow centered) := by rw [true_row]; exact zeta_vanishing
  have hd := ht.sub hv
  let x (j : ℕ) : ℝ := (1 + centered j)⁻¹ - (1 + y j)⁻¹
  have hvx : Vanishing (fun j => (x j : ℂ)) := by
    simpa only [x, Complex.ofReal_sub, reciprocalRow] using hd
  obtain ⟨s,hs⟩ := h
  refine alternating_obstruction ⟨s,?_⟩ hvx
  filter_upwards [hs] with j hj
  have hc : 0 < centered j :=
    lt_of_lt_of_le (by positivity) (first_site_le_centered j)
  have hc' : 0 < 1 + centered j := by positivity
  unfold x
  rw [inv_sub_inv hc'.ne' (hy j).ne', add_sub_add_left_eq_sub,
    ← mul_div_assoc, ← mul_div_assoc]
  exact div_pos hj (mul_pos hc' (hy j))

theorem model_excluded (k : ℕ) {c t : ℝ} (hc : c ≠ 0)
    (hpos : ∀ j, 0 < 1 + model k c t j) :
    ¬ Vanishing (reciprocalRow (model k c t)) :=
  alternating_reciprocal hpos (wave_tail_sign k hc)

/-- Within the two-wave family, decay of reciprocal differences forces
the designated coordinate to equal the true zeta coordinate. -/
theorem model_fixed_site (k : ℕ) (c t : ℝ) (hp : ∀ j, 0 < 1 + model k c t j)
    (hv : Vanishing (reciprocalRow (model k c t))) :
    model k c t k = centered k := by
  have hc : c = 0 := by
    by_contra hn
    exact model_excluded k hn hp hv
  rw [model, direction_zero, hc, zero_mul, mul_zero, add_zero, add_zero]

theorem subpower_vanishing {f : ℕ → ℂ} (h : Subpower (delta f)) : Vanishing f := by
  have hs : Summable (fun k => ‖delta f k‖) := by
    simpa only [Moment, Real.rpow_zero, one_mul] using h.moment (t := 0) (by norm_num)
  exact hs.of_norm.tendsto_atTop_zero

#print axioms alternating_obstruction
#print axioms zeta_vanishing
#print axioms model_excluded
#print axioms model_fixed_site
#print axioms subpower_vanishing

end Secondgen.Admission.OddURH

end
