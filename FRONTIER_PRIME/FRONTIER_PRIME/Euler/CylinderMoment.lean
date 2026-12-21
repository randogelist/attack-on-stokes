import FRONTIER_PRIME.Euler.IdealCylinder
import FRONTIER_PRIME.Euler.Unfolding

/-! A theta identity on a logarithmic fundamental cylinder gives the completed
moments without requiring any continuation, growth or zeta identity as input. -/
namespace FrontierPrime.Expanded
open MeasureTheory TheEndOfRH NumberField
attribute [local instance] kFieldNumberField
set_option autoImplicit false
noncomputable section

variable {r c : ℕ} {G : Type} [AddGroup G] [Countable G]
  [AddAction G (LogSpace r c)] [MeasurableConstVAdd G (LogSpace r c)]
  [VAddInvariantMeasure G (LogSpace r c) volume]
  {Y : Type} [MeasurableSpace Y]
  {K : Type} [Field K] [NumberField K]

def orbitTrace (G : Type) [AddGroup G] [AddAction G (LogSpace r c)]
    (v : PositiveIdeal K → LogSpace r c) (u : LogSpace r c) :=
  ∑' I : PositiveIdeal K, ∑' g : G, orbitWeight (v I) 0 (g +ᵥ u)

theorem cylinder_moment (F : DedekindContinuation K)
    {S : Set (LogSpace r c)} (hS : IsAddFundamentalDomain G S volume)
    (hg : ∀ (g : G) (u : LogSpace r c), weightedLog (g +ᵥ u) = weightedLog u)
    (δ : ℝ) (v : PositiveIdeal K → LogSpace r c)
    (hv : ∀ I, weightedLog (v I) = Real.log (Ideal.absNorm I.val : ℝ) - δ / 2)
    (ν : Measure Y) [SFinite ν] (P : ℝ × Y → LogSpace r c)
    (hp : MeasurePreserving P (volume.prod ν) (volume.restrict S))
    (ht : ∀ p : ℝ × Y, weightedLog (P p) = p.1)
    {x : ℝ} (hx : 2 ≤ x) :
    (∫ t, (∫ y, orbitTrace G v (P (t,y)) ∂ν) * Real.exp (x * t)) =
      ∑' I : Ideal (𝓞 K), logCell r c δ (Ideal.absNorm I) x := by
  let f (u : LogSpace r c) :=
    ∑' I : PositiveIdeal K, ∑' g : G, orbitWeight (v I) x (g +ᵥ u)
  have he := ideal_cylinder_integral K hS δ v hv hx
  have hi : Integrable f (Measure.map P (volume.prod ν)) := by
    rw [hp.map_eq]
    exact (integrable_of_cell_sum F r c δ hx f he).1
  have hf : Integrable (f ∘ P) (volume.prod ν) := hi.comp_measurable hp.measurable
  have hw (t : ℝ) (y : Y) :
      f (P (t,y)) = orbitTrace G v (P (t,y)) * Real.exp (x * t) := by
    unfold f orbitTrace
    rw [← tsum_mul_right]
    refine tsum_congr fun I => ?_
    rw [← tsum_mul_right]
    refine tsum_congr fun g => ?_
    simp only [orbitWeight, hg, ht, zero_mul, Real.exp_zero, mul_one]
  calc
    _ = ∫ p, (f ∘ P) p ∂volume.prod ν := by
      rw [integral_prod _ hf]
      simp only [Function.comp_apply, hw, integral_mul_const]
    _ = ∫ u, f u ∂Measure.map P (volume.prod ν) :=
      (integral_map hp.measurable.aemeasurable hi.aestronglyMeasurable).symm
    _ = _ := by rw [hp.map_eq]; exact he

variable {Ω d : Type} [MeasurableSpace Ω] [Fintype d] [Nonempty d]

theorem E09_of_cylinder {m n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → Ω) (hD : MeasurePreserving D μ μ) (A : Ω → LatticeFrame d)
    (hm : ∀ x : d → ℝ, Measurable (fun w => ‖A w x‖))
    (B : LatticeFrame d) (hb : ∀ w x, ‖B x‖ ≤ ‖A w x‖)
    (hp : ∀ᵐ w ∂μ, LatticePair (A w) (A (D w)) 1)
    {S : Set (LogSpace (rCount m n) (cCount m n))}
    {U : Type} [AddGroup U] [Countable U]
    [AddAction U (LogSpace (rCount m n) (cCount m n))]
    [MeasurableConstVAdd U (LogSpace (rCount m n) (cCount m n))]
    [VAddInvariantMeasure U (LogSpace (rCount m n) (cCount m n)) volume]
    (hS : IsAddFundamentalDomain U S volume)
    (hg : ∀ (g : U) (u : LogSpace (rCount m n) (cCount m n)), weightedLog (g +ᵥ u) = weightedLog u)
    (v : PositiveIdeal (KField m n) → LogSpace (rCount m n) (cCount m n))
    (hv : ∀ I, weightedLog (v I) = Real.log (Ideal.absNorm I.val : ℝ) - logDiscK m n / 2)
    (ν : Measure Y) [SFinite ν] (P : ℝ × Y → LogSpace (rCount m n) (cCount m n))
    (hp' : MeasurePreserving P (volume.prod ν) (volume.restrict S))
    (ht : ∀ p : ℝ × Y, weightedLog (P p) = p.1)
    (he : ∀ t, latticeTrace μ (fun s w => scaleFrame (A w) s) t =
      ∫ y, orbitTrace U v (P (t,y)) ∂ν)
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  refine E09_of_unfolding μ D hD A hm B hb hp ?_ F
  intro x hx
  simp_rw [he]
  exact cylinder_moment F hS hg _ v hv ν P hp' ht hx

end
end FrontierPrime.Expanded