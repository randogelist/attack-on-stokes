import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCompactGRH
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSparseIdentity
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHFiniteUniversal

/-!
# Remove known Dirichlet factors before testing the reciprocal samples

Only the residual sequence needs a cancellation estimate. An arbitrary
unbounded set of exact odd sample matches identifies a single fixed
comparison series, using uniqueness of convergent Dirichlet series.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter

def RegularRight (F : ℂ → ℂ) : Prop :=
  HasInverseSeries F ∧ (∀ s : ℂ, 1 < s.re → F s ≠ 0) ∧
  ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → DifferentiableAt ℂ F s

theorem RegularRight.remove {F D : ℂ → ℂ} (h : RegularRight F) (hd : DirichletPart D) :
    RegularRight (fun s => F s * (D s)⁻¹) := by
  refine ⟨h.1.mul hd.series.2, fun z hz => mul_ne_zero (h.2.1 z hz)
    (inv_ne_zero (hd.nonzero hz)), ?_⟩
  intro z hz hn
  have ha := hd.regular hz hn
  exact (h.2.2 z hz hn).mul (ha.2.inv ha.1)

theorem sparse_samples_eq {F G : ℂ → ℂ} (hf : HasInverseSeries F)
    (hg : HasInverseSeries G) (he : ∃ᶠ j : ℕ in atTop, samples F j = samples G j) :
    samples F = samples G := by
  funext j
  unfold samples
  rw [inverse_eq_of_frequent hf hg he (s := 3+2*(j:ℂ)) (by
    simp
    linarith [Nat.cast_nonneg (α := ℝ) j])]

def Matches (F D G : ℂ → ℂ) : Prop :=
  ∃ᶠ j : ℕ in atTop, D (3 + 2 * (j:ℂ)) / F (3 + 2 * (j:ℂ)) = samples G j

theorem matches_exact {F D G : ℂ → ℂ} (hf : HasInverseSeries F) (hd : DirichletPart D)
    (hg : HasInverseSeries G) (he : Matches F D G) :
    samples (fun s => F s * (D s)⁻¹) = samples G := by
  apply sparse_samples_eq (hf.mul hd.series.2) hg
  unfold Matches at he
  refine he.mono fun j hj => ?_
  simpa only [samples, mul_inv_rev, inv_inv, div_eq_mul_inv] using hj

theorem right_of_remainder {F D G : ℂ → ℂ} (hf : RegularRight F)
    (hd : DirichletPart D) (hg : HasInverseSeries G) (he : Matches F D G)
    (hq : Quarter (samples G)) {s : ℂ} (hs : 1/2 < s.re) (hn : s ≠ 1) :
    F s ≠ 0 := by
  obtain ⟨hi,hz,ha⟩ := hf.remove hd
  have hu := right_of_quarter hi hz ha
    ((matches_exact hf.1 hd hg he).symm ▸ hq) hs hn
  intro h
  exact hu (by rw [h, zero_mul])

theorem quarter_one : Quarter (samples (fun _ => 1)) := by
  have h₀ (k : ℕ) : delta (samples (fun _ => 1)) (k+1) = 0 := by
    have he : samples (fun _ => 1) = fun _ => 1 := by funext j; simp [samples]
    rw [he]
    have hc : delta (fun _ => 1) k = delta (fun _ => 1) k - delta (fun _ => 1) (k+1) :=
      delta_shift_one (fun _ => 1) k
    exact sub_eq_self.mp hc.symm
  intro x _ _
  rw [← summable_nat_add_iff 1]
  simp only [h₀, mul_zero, norm_zero]
  exact summable_zero

/-- No cancellation estimate for the factors is needed. -/
theorem right_of_sparse_dirichlet {F D : ℂ → ℂ} (hf : RegularRight F)
    (hd : DirichletPart D)
    (he : ∃ᶠ j : ℕ in atTop, F (3+2*(j:ℂ)) = D (3+2*(j:ℂ)))
    {s : ℂ} (hs : 1/2 < s.re) (hn : s ≠ 1) : F s ≠ 0 := by
  refine right_of_remainder hf hd one_inverse_series ?_ quarter_one hs hn
  unfold Matches
  refine he.mono fun j hj => ?_
  have h : 1 < (3+2*(j:ℂ)).re := by
    simp
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [hj, div_self (hd.nonzero h), samples, inv_one]

theorem right_of_residual_panels {F D G : ℂ → ℂ} (hf : RegularRight F)
    (hd : DirichletPart D) (hg : HasInverseSeries G) (he : Matches F D G)
    (h : FrequentTest (UniformTest (delta (samples G))))
    {s : ℂ} (hs : 1/2 < s.re) (hn : s ≠ 1) : F s ≠ 0 :=
  right_of_remainder hf hd hg he
    (subpower_quarter ((cancellation_iff _).mp ((frequent_uniform_iff _).mp h))) hs hn

#print axioms RegularRight.remove
#print axioms sparse_samples_eq
#print axioms matches_exact
#print axioms right_of_remainder
#print axioms right_of_sparse_dirichlet
#print axioms right_of_residual_panels

end Secondgen.Admission.OddURH

end
