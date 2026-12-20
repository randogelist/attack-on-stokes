import FRONTIER_PRIME.Euler.LatticeMellin
import FRONTIER_PRIME.Euler.LatticeMoments

/-! The remaining arithmetic identity is an average of absolutely
convergent Epstein sums over the norm-one parameters. -/
namespace FrontierPrime.Expanded
open MeasureTheory TheEndOfRH Filter
attribute [local instance] kFieldNumberField
set_option autoImplicit false

variable {Ω d : Type} [MeasurableSpace Ω] [Fintype d] [Nonempty d]

theorem trace_mellin (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → LatticeFrame d)
    (hm : Measurable (fun p : ℝ × Ω => latticeTheta (scaleFrame (A p.2) p.1)))
    {x : ℝ} (hx : 2 ≤ x) (hi : Integrable (fun w => epsteinSum (A w) x) μ) :
    let k := latticeTrace μ (fun t w => scaleFrame (A w) t)
    Integrable (fun t => k t * Real.exp (x * t)) ∧
      (∫ t, k t * Real.exp (x * t)) =
        radialFactor (Fintype.card d) x * ∫ w, epsteinSum (A w) x ∂μ := by
  let f (p : ℝ × Ω) := (latticeTheta (scaleFrame (A p.2) p.1) - 1) * Real.exp (x * p.1)
  have hc : Measurable f :=
    (hm.sub measurable_const).mul (measurable_const.mul measurable_fst).exp
  have hn (p : ℝ × Ω) : ‖f p‖ = f p := Real.norm_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (latticeTheta_ge_one _)) (Real.exp_pos _).le)
  have he (w : Ω) : (∫ t, f (t,w)) = radialFactor (Fintype.card d) x * epsteinSum (A w) x :=
    (lattice_mellin (A w) hx).2
  have hb : Integrable f (volume.prod μ) := by
    refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall (fun w => (lattice_mellin (A w) hx).1)
    · simp_rw [hn,he]
      exact hi.const_mul _
  have htrace (t : ℝ) :
      latticeTrace μ (fun u w => scaleFrame (A w) u) t * Real.exp (x * t) =
        ∫ w, f (t,w) ∂μ := by
    rw [latticeTrace, ← integral_mul_const]
  dsimp only
  simp_rw [htrace]
  refine ⟨hb.integral_prod_left, ?_⟩
  rw [← integral_prod f hb, integral_prod_symm f hb]
  simp_rw [he, integral_const_mul]

theorem E09_of_epstein_average {m n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → Ω) (hD : MeasurePreserving D μ μ) (A : Ω → LatticeFrame d)
    (hm : Measurable (fun p : ℝ × Ω => latticeTheta (scaleFrame (A p.2) p.1)))
    (hi : ∀ t : ℝ, Integrable (fun w => latticeTheta (scaleFrame (A w) t)) μ)
    (hp : ∀ᵐ w ∂μ, LatticePair (A w) (A (D w)) 1)
    (hu : ∀ x : ℝ, 2 ≤ x → Integrable (fun w => epsteinSum (A w) x) μ ∧
      ((radialFactor (Fintype.card d) x * (∫ w, epsteinSum (A w) x ∂μ) : ℝ) : ℂ) =
        dedekindMoment (KField m n) (rCount m n) (cCount m n) (logDiscK m n) x)
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  refine E09_of_lattice_moments μ D hD (fun t w => scaleFrame (A w) t) hi ?_ ?_ ?_ F
  · intro t _
    filter_upwards [hp] with w hw
    exact scale_pair hw t
  · have hme : Measurable (fun p : ℝ × Ω => latticeTheta (scaleFrame (A p.2) p.1) - 1) :=
      hm.sub measurable_const
    exact (hme.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  · intro x hx
    obtain ⟨hi',he⟩ := trace_mellin μ A hm hx (hu x hx).1
    exact ⟨hi', (congrArg (fun y : ℝ => (y : ℂ)) he).trans (hu x hx).2⟩

end FrontierPrime.Expanded
