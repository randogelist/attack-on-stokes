import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInterpolation

/-!
# Positive moment majorant

The finite differences of the direct zeta samples are positive moments.
They dominate the reciprocal zeta differences and every character twist
term by term after passing to the Dirichlet series.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

def major (k : ℕ) : ℝ := ‖delta (fun j => riemannZeta (3 + 2 * (j : ℂ))) k‖

theorem major_node_mem (n : ℕ) : node n ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by simp)
  unfold node
  refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (by positivity)⟩
  exact (one_div_le_one_div_of_le zero_lt_one h).trans (by norm_num)

private theorem sample_right (j : ℕ) : 1 < (3 + 2 * (j : ℂ)).re := by
  simp <;> linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem direct_samples (j : ℕ) :
    LSeriesHasSum 1 (3 + 2 * (j : ℂ)) (riemannZeta (3 + 2 * (j : ℂ))) :=
  LSeriesHasSum_one (sample_right j)

/-- Taking the norm does not lose any mass for the direct samples. -/
theorem major_sum (k : ℕ) :
    HasSum (fun n => (1 / ((n : ℝ) + 1) ^ 3) * node n ^ k) (major k) := by
  let t (n : ℕ) : ℝ := (1 / ((n : ℝ) + 1) ^ 3) * node n ^ k
  let d := delta (fun j => riemannZeta (3 + 2 * (j : ℂ))) k
  have hc : HasSum (fun n => (t n : ℂ)) d := by
    refine (delta_moment (f := fun j => riemannZeta (3 + 2 * (j : ℂ)))
      direct_samples k).congr_fun ?_
    intro n
    simp only [t, atom, Pi.one_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  have hr : HasSum t d.re := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re hc
  have hd : (d.re : ℂ) = d := (Complex.hasSum_ofReal.mpr hr).unique hc
  have hp : 0 ≤ d.re := by
    rw [← hr.tsum_eq]
    refine tsum_nonneg fun n => ?_
    unfold t
    exact mul_nonneg (by positivity) (pow_nonneg (major_node_mem n).1 k)
  change HasSum t ‖d‖
  rw [← hd, Complex.norm_of_nonneg hp]
  exact hr

theorem major_antitone : Antitone major := by
  intro k l hkl
  refine hasSum_le (fun n => ?_) (major_sum l) (major_sum k)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (major_node_mem n).1 (major_node_mem n).2 hkl) (by positivity)

theorem major_control : Control (fun j => riemannZeta (3 + 2 * (j : ℂ))) 1 := by
  intro x hx hx'
  have hs : 1 < (3 - 2 * (x : ℂ)).re := by simp <;> linarith
  exact (interpolate (f := fun j => riemannZeta (3 + 2 * (j : ℂ)))
    hx direct_samples (LSeriesHasSum_one hs)).summable.norm

/-- A coefficient bound suffices for comparison with the same positive series. -/
theorem moment_major {g f : ℕ → ℂ}
    (h : ∀ j : ℕ, LSeriesHasSum g (3 + 2 * (j : ℂ)) (f j))
    (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) (k : ℕ) : ‖delta f k‖ ≤ major k := by
  refine (delta_moment h k).norm_le_of_bounded (major_sum k) ?_
  intro n
  have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity)]
  rw [norm_mul, atom, norm_div, norm_pow, hn, norm_pow,
    Complex.norm_of_nonneg (major_node_mem n).1]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hg _) (by positivity)) (pow_nonneg (major_node_mem n).1 k)

open scoped LSeries.notation ArithmeticFunction.Moebius

private theorem moebius_bound (n : ℕ) : ‖(μ n : ℂ)‖ ≤ 1 := by
  norm_cast
  exact ArithmeticFunction.abs_moebius_le_one

theorem zeta_major (k : ℕ) : ‖delta (samples riemannZeta) k‖ ≤ major k := by
  refine moment_major (g := ↗μ) ?_ moebius_bound k
  intro j
  have hs := sample_right j
  refine LSeriesHasSum_iff.mpr ⟨ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs, ?_⟩
  rw [samples, ← LSeries_one_eq_riemannZeta hs]
  exact (inv_eq_of_mul_eq_one_right (LSeries_one_mul_Lseries_moebius hs)).symm

theorem dirichlet_major {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ) :
    ‖delta (samples χ.LFunction) k‖ ≤ major k := by
  refine moment_major (g := ↗χ * ↗μ) ?_ ?_ k
  · intro j
    have hs := sample_right j
    refine LSeriesHasSum_iff.mpr ⟨χ.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs), ?_⟩
    rw [samples, χ.LFunction_eq_LSeries hs]
    exact (inv_eq_of_mul_eq_one_right
      (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)).symm
  · intro n
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg (μ n : ℂ))
      (χ.norm_le_one n)).trans (moebius_bound n)

#print axioms major_sum
#print axioms major_antitone
#print axioms major_control
#print axioms zeta_major
#print axioms dirichlet_major

end Secondgen.Admission.OddURH

end
