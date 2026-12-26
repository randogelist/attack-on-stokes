import Spine.TrialBounds
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.GroupWithZero

/-! Continuity for the finite trigonometric trial coordinates. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

variable {k : ℕ} {Γ : Set ℝ}

/-- The frequencies of a linear combination stay inside a single finite set,
even when some of its coefficients vanish. -/
private theorem continuous_frequency_sum {X : Type*} [TopologicalSpace X]
    (u : Fin (k + 1) → TrigPoly) (P : TrigPoly →ₗ[ℝ] (ℕ →₀ ℝ))
    (c : X → Fin (k + 1) → ℝ) (hc : Continuous c)
    (g : ℕ → X → ℝ → ℝ) (hz : ∀ n x, g n x 0 = 0)
    (hg : ∀ n (v : X → ℝ), Continuous v → Continuous (fun x => g n x (v x))) :
    Continuous (fun x => (P (∑ j, c x j • u j)).sum (fun n a => g n x a)) := by
  let s := Finset.univ.biUnion (fun j => (P (u j)).support)
  have hs (x : X) : (P (∑ j, c x j • u j)).support ⊆ s := by
    simp only [map_sum, map_smul]
    refine Finsupp.support_finsetSum.trans ?_
    intro n hn
    obtain ⟨j, hj, hjn⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finsupp.support_smul hjn⟩
  have heq : (fun x => (P (∑ j, c x j • u j)).sum (fun n a => g n x a)) =
      (fun x => ∑ n ∈ s, g n x (P (∑ j, c x j • u j) n)) := by
    funext x
    exact Finsupp.sum_of_support_subset _ (hs x) (fun n a => g n x a) (fun n _ => hz n x)
  rw [heq]
  refine continuous_finsetSum s ?_
  intro n _
  apply hg n
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ ?_
  intro j _
  exact ((continuous_apply j).comp hc).mul continuous_const

theorem continuous_trialEnergy (u : Fin (k + 1) → TrigPoly) :
    Continuous (fun c : Fin (k + 1) → ℝ => dirichletEnergy (∑ j, c j • u j)) := by
  unfold dirichletEnergy
  refine continuous_const.mul (Continuous.add ?_ ?_)
  · exact continuous_frequency_sum u (LinearMap.fst ℝ _ _) id continuous_id
      (fun n _ a => (n : ℝ) * a ^ 2) (by simp)
      (fun _ _ hv => continuous_const.mul (hv.pow 2))
  · exact continuous_frequency_sum u (LinearMap.snd ℝ _ _) id continuous_id
      (fun n _ b => ((n + 1 : ℕ) : ℝ) * b ^ 2) (by simp)
      (fun _ _ hv => continuous_const.mul (hv.pow 2))

theorem continuous_trialEval (u : Fin (k + 1) → TrigPoly) :
    Continuous (fun x : (Fin (k + 1) → ℝ) × ℝ => trigEval (∑ j, x.1 j • u j) x.2) := by
  unfold trigEval
  refine Continuous.add ?_ ?_
  · exact continuous_frequency_sum u (LinearMap.fst ℝ _ _) Prod.fst continuous_fst
      (fun n x a => a * Real.cos ((n : ℝ) * x.2)) (by simp)
      (fun _ _ hv => hv.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))
  · exact continuous_frequency_sum u (LinearMap.snd ℝ _ _) Prod.fst continuous_fst
      (fun n x b => b * Real.sin (((n + 1 : ℕ) : ℝ) * x.2)) (by simp)
      (fun _ _ hv => hv.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))

/-- Restrict the measure first so the parametric integral runs over a compact interval. -/
theorem continuous_trialMass (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (u : Fin (k + 1) → TrigPoly) :
    Continuous (fun c : Fin (k + 1) → ℝ => bdryL2 Γ (∑ j, c j • u j)) := by
  have hsub : Γ ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) := hΓ.trans Set.Ico_subset_Icc_self
  have h := continuous_parametric_integral_of_continuous
    (μ := volume.restrict Γ) (s := Set.Icc (0 : ℝ) (2 * Real.pi))
    (f := fun (c : Fin (k + 1) → ℝ) (θ : ℝ) => (trigEval (∑ j, c j • u j) θ) ^ 2)
    (by
      unfold Function.uncurry
      exact (continuous_pow 2).comp (continuous_trialEval u)) isCompact_Icc
  simp only [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub] at h
  exact h

theorem continuousOn_trialQuot (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (u : Fin (k + 1) → TrigPoly) (hu : TrialInjective Γ u) :
    ContinuousOn (trialQuot Γ u) (Metric.sphere 0 1) := by
  refine (continuous_trialEnergy u).continuousOn.div (continuous_trialMass hΓ u).continuousOn ?_
  intro c hc
  refine (hu c ?_).ne'
  intro hzero
  rw [Metric.mem_sphere, hzero, dist_self] at hc
  exact zero_ne_one hc

theorem trialValues_bdd (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (u : Fin (k + 1) → TrigPoly) (hu : TrialInjective Γ u) :
    BddAbove (trialValues Γ u) :=
  trialValues_bdd_of_continuous u (continuousOn_trialQuot hΓ u hu)

end SteklovOdd
