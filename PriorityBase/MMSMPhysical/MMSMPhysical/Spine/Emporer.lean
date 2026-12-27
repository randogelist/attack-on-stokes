import MMSMPhysical.Spine.Frontier
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! BX54, the one-sided estimate of (127). The law of the observed vector
is its actual pushforward. All trials use the same omitted energy. -/

noncomputable section
open MeasureTheory BTierLeanTreeMirror MMSMQuantumExclusion Set
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace MMSMPhysical

def squaredDistance {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  ∑ r, (x r - y r) ^ 2

/-- A finite family of ball tests on one viscosity and horizon. To use
a mesh cell, take its worst endpoint radius for each trial. The local
input is soundness with the true omitted energy restored. -/
structure Screen (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) where
  dim : ℕ
  count : ℕ
  observe : Data i →L[ℝ] (Fin dim → ℝ)
  center : Fin count → Fin dim → ℝ
  radiusSq : Fin count → ℝ
  tail : Data i → ℝ
  tail_nonneg : ∀ a, 0 ≤ tail a
  measurable_tail : Measurable tail
  margin : ℝ
  positive : 0 < margin
  sound : ∀ a j, squaredDistance (observe a) (center j) + tail a < radiusSq j →
    ExtendsPast i ν n a

namespace Screen

variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {n : ℕ} (S : Screen i ν n)

def missed : Set (Fin S.dim → ℝ) :=
  {x | ∀ j, S.radiusSq j ≤ squaredDistance x (S.center j) + S.margin}

theorem measurable_missed : MeasurableSet S.missed := by
  have he : S.missed =
      ⋂ j, {x | S.radiusSq j ≤ squaredDistance x (S.center j) + S.margin} := by
    ext x
    simp only [missed, Set.mem_setOf_eq, Set.mem_iInter]
  rw [he]
  refine MeasurableSet.iInter fun j => ?_
  have h : Continuous (fun x => squaredDistance x (S.center j) + S.margin) := by
    unfold squaredDistance
    fun_prop
  exact (isClosed_le continuous_const h).measurableSet

theorem gaussian_observations (L : FixedLaw (Data i)) :
    ProbabilityTheory.IsGaussian (L.μ.map S.observe) := by
  letI : ProbabilityTheory.IsGaussian L.μ := L.gaussian
  exact ProbabilityTheory.isGaussian_map_of_measurable S.observe.continuous.measurable

def upper (L : FixedLaw (Data i)) : ℝ≥0∞ :=
  L.μ.map S.observe S.missed +
    (∫⁻ a, ENNReal.ofReal (S.tail a) ∂L.μ) / ENNReal.ofReal S.margin

theorem loss_le (L : FixedLaw (Data i)) (F : Flow i ν) :
    L.μ (F.evolution.survives n)ᶜ ≤ S.upper L := by
  let tail := fun a => ENNReal.ofReal (S.tail a)
  let ε := ENNReal.ofReal S.margin
  have he : ε ≠ 0 := (ENNReal.ofReal_pos.mpr S.positive).ne'
  have ht : Measurable tail := S.measurable_tail.ennreal_ofReal
  have sub : (F.evolution.survives n)ᶜ ⊆
      (S.observe ⁻¹' S.missed) ∪ {a | ε ≤ tail a} := by
    intro a ha
    by_cases h : ε ≤ tail a
    · exact Or.inr h
    · left
      have hsmall : S.tail a < S.margin :=
        (ENNReal.ofReal_lt_ofReal_iff S.positive).mp (lt_of_not_ge h)
      intro j
      apply le_of_not_gt
      intro hj
      have htest : squaredDistance (S.observe a) (S.center j) + S.tail a <
          S.radiusSq j := by
        exact (add_lt_add_of_le_of_lt
          (le_refl (squaredDistance (S.observe a) (S.center j))) hsmall).trans hj
      exact ha (F.extended_survives (S.sound a j htest))
  unfold upper
  rw [Measure.map_apply S.observe.continuous.measurable S.measurable_missed]
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add le_rfl (meas_ge_le_lintegral_div ht.aemeasurable he ENNReal.ofReal_ne_top)

end Screen

/-- Arbitrary positive tolerances are essential. This condition makes no
reference to the maximal lifetime, a global graph, or an integral action. -/
def Exhausts (L : Laws) : Prop :=
  ∀ (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) (δ : ℝ≥0∞),
    0 < δ → ∃ S : Screen i ν n, S.upper (L i) < δ

theorem windows_of_exhaustion (L : Laws) (F : Flows) (h : Exhausts L)
    (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) :
    law L i ((profile F i ν).survives n)ᶜ = 0 := by
  by_contra hn
  obtain ⟨S, hS⟩ := h i ν n _ (pos_iff_ne_zero.mpr hn)
  exact (not_lt_of_ge (S.loss_le (L i) (F i ν))) hS

end MMSMPhysical
end
