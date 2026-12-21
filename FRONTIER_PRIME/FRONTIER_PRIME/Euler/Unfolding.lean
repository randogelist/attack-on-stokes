import FRONTIER_PRIME.Euler.LatticeMoments
import FRONTIER_PRIME.Euler.ScalePair
import FRONTIER_PRIME.Euler.CellIntegral

/-! A sufficient arithmetic construction for E09. Uniform separation and
measurability in the parameter imply all needed integration bounds. -/
namespace FrontierPrime.Expanded
open MeasureTheory TheEndOfRH NumberField
attribute [local instance] kFieldNumberField
set_option autoImplicit false

variable {Ω d : Type} [MeasurableSpace Ω] [Fintype d] [Nonempty d]

private theorem lattice_gaussian_sum (A : LatticeFrame d) :
    Summable (fun n : d → ℤ => Real.exp (-Real.pi * ‖A (fun i => (n i : ℝ))‖^2)) := by
  apply Complex.summable_ofReal.mp
  simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    using (gaussian_series A).1

private theorem theta_mono {A B : LatticeFrame d}
    (h : ∀ x : d → ℝ, ‖B x‖ ≤ ‖A x‖) : latticeTheta A ≤ latticeTheta B := by
  refine (lattice_gaussian_sum A).tsum_le_tsum ?_ (lattice_gaussian_sum B)
  intro n
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg _) (h _) 2) (neg_nonpos.mpr Real.pi_pos.le))

private theorem measurable_slice (f : ℝ × Ω → ℝ) (hf : Measurable f) (t : ℝ) :
    Measurable (fun w => f (t,w)) := by
  have hi : Measurable (fun w : Ω => (t,w)) :=
    (measurable_const : Measurable (fun _ : Ω => t)).prodMk measurable_id
  exact hf.comp hi

theorem scaled_theta_measurable (A : Ω → LatticeFrame d)
    (hm : ∀ x : d → ℝ, Measurable (fun w => ‖A w x‖)) :
    Measurable (fun p : ℝ × Ω => latticeTheta (scaleFrame (A p.2) p.1)) := by
  unfold latticeTheta
  refine Measurable.tsum (fun n => ?_)
  have hx : Measurable (fun p : ℝ × Ω => ‖A p.2 (fun i => (n i : ℝ))‖) :=
    (hm (fun i => (n i : ℝ))).comp measurable_snd
  simp only [scaleFrame_apply, norm_smul]
  fun_prop

theorem scaled_theta_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → LatticeFrame d)
    (hm : ∀ x : d → ℝ, Measurable (fun w => ‖A w x‖))
    (B : LatticeFrame d) (hb : ∀ w x, ‖B x‖ ≤ ‖A w x‖) (t : ℝ) :
    Integrable (fun w => latticeTheta (scaleFrame (A w) t)) μ := by
  have hh := measurable_slice _ (scaled_theta_measurable A hm) t
  have hi : Integrable (fun _ : Ω => latticeTheta (scaleFrame B t)) μ := integrable_const _
  refine hi.mono' hh.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (zero_le_one.trans (latticeTheta_ge_one _))]
  refine theta_mono ?_
  intro x
  rw [scaleFrame_apply, scaleFrame_apply, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hb w x) (norm_nonneg _)

theorem E09_of_unfolding {m n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → Ω) (hD : MeasurePreserving D μ μ) (A : Ω → LatticeFrame d)
    (hm : ∀ x : d → ℝ, Measurable (fun w => ‖A w x‖))
    (B : LatticeFrame d) (hb : ∀ w x, ‖B x‖ ≤ ‖A w x‖)
    (hp : ∀ᵐ w ∂μ, LatticePair (A w) (A (D w)) 1)
    (hu : ∀ x : ℝ, 2 ≤ x →
      (∫ t, latticeTrace μ (fun s w => scaleFrame (A w) s) t * Real.exp (x * t)) =
        ∑' I : Ideal (𝓞 (KField m n)),
          logCell (rCount m n) (cCount m n) (logDiscK m n) (Ideal.absNorm I) x)
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  have hc := scaled_theta_measurable A hm
  refine E09_of_lattice_moments μ D hD (fun t w => scaleFrame (A w) t) ?_ ?_ ?_ ?_ F
  · exact scaled_theta_integrable μ A hm B hb
  · intro t _
    filter_upwards [hp] with w hw
    exact scale_pair hw t
  · have hme : Measurable (fun p : ℝ × Ω => latticeTheta (scaleFrame (A p.2) p.1) - 1) :=
      hc.sub measurable_const
    exact (hme.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  · intro x hx
    exact integrable_of_cell_sum F _ _ _ hx _ (hu x hx)

end FrontierPrime.Expanded
