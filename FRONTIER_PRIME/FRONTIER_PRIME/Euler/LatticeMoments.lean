import FRONTIER_PRIME.Euler.LatticeAverage

/-! The averaged lattice theta function can be identified by unfolding its
positive real moments. Pointwise identification with fieldTheta is unnecessary. -/
namespace FrontierPrime.Expanded
open MeasureTheory TheEndOfRH
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem reflection_of_matching_moments {m n : ℕ} (k : ℝ → ℝ)
    (hm : Measurable k) (hk : ∀ t, 0 ≤ k t)
    (hu : ∀ x : ℝ, 2 ≤ x → Integrable (fun t => k t * Real.exp (x * t)) ∧
      ((∫ t, k t * Real.exp (x * t) : ℝ) : ℂ) =
        dedekindMoment (KField m n) (rCount m n) (cCount m n) (logDiscK m n) x)
    {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ t : ℝ, 0 < t → k (-t) = Real.exp t * k t + a * (Real.exp t - 1)) :
    ThetaReflection m n := by
  have hd := idealGamma_spec (KField m n) (rCount m n) (cCount m n) (logDiscK m n)
  have heq : fieldMeasure m n = volume.withDensity (fun t => ENNReal.ofReal (k t)) := by
    refine moment_unique (fun x hx => (hd x hx).1)
      (fun x hx => (density_moment hm hk x (hu x hx).1).1) ?_
    intro x hx
    rw [(density_moment hm hk x (hu x hx).1).2]
    exact Complex.ofReal_injective ((hd x hx).2.trans (hu x hx).2.symm)
  refine ⟨a,ha,?_⟩
  rw [heq]
  exact reflection_of_density ha hm hk he

variable {Ω d : Type} [MeasurableSpace Ω] [Fintype d]

theorem latticeTheta_ge_one (A : LatticeFrame d) : 1 ≤ latticeTheta A := by
  have h : Summable (fun n : d → ℤ =>
      Real.exp (-Real.pi * ‖A (fun i => (n i : ℝ))‖^2)) := by
    apply Complex.summable_ofReal.mp
    simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
      using (gaussian_series A).1
  have hz := h.le_tsum (0 : d → ℤ) (fun _ _ => (Real.exp_pos _).le)
  simpa only [Pi.zero_apply, Int.cast_zero, show (fun _ : d => (0 : ℝ)) = 0 from rfl,
    map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero,
    latticeTheta] using hz

noncomputable def latticeTrace (μ : Measure Ω) (A : ℝ → Ω → LatticeFrame d) (t : ℝ) :=
  ∫ w, latticeTheta (A t w) - 1 ∂μ

theorem E09_of_lattice_moments {m n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → Ω) (hD : MeasurePreserving D μ μ)
    (A : ℝ → Ω → LatticeFrame d)
    (hi : ∀ t : ℝ, Integrable (fun w => latticeTheta (A t w)) μ)
    (hp : ∀ t : ℝ, 0 < t → ∀ᵐ w ∂μ, LatticePair (A (-t) w) (A t (D w)) (Real.exp t))
    (hm : Measurable (latticeTrace μ A))
    (hu : ∀ x : ℝ, 2 ≤ x → Integrable (fun t => latticeTrace μ A t * Real.exp (x * t)) ∧
      ((∫ t, latticeTrace μ A t * Real.exp (x * t) : ℝ) : ℂ) =
        dedekindMoment (KField m n) (rCount m n) (cCount m n) (logDiscK m n) x)
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  have hk (t : ℝ) : 0 ≤ latticeTrace μ A t :=
    integral_nonneg (fun _ => sub_nonneg.mpr (latticeTheta_ge_one _))
  exact E09_of_theta (reflection_of_matching_moments (latticeTrace μ A) hm hk hu
    (a := μ.real Set.univ) measureReal_nonneg
    (fun t ht => lattice_average_reflection μ D hD A hi t (hp t ht))) F

end FrontierPrime.Expanded
