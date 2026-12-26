import Spine.TrialBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.DiscreteSubset

/-! Any tuple that works on one boundary set works on every positive-length
subset of a period. In particular the approximating upper trials also supply
the nonempty family required by the lower min–max bound. -/

namespace SteklovOdd

open Filter MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem analyticOnNhd_trigEval (p : TrigPoly) :
    AnalyticOnNhd ℝ (trigEval p) Set.univ := by
  intro x _
  have hlin (a : ℝ) : AnalyticAt ℝ (fun θ : ℝ => a * θ) x :=
    (analyticAt_const (v := a)).mul analyticAt_id
  unfold trigEval Finsupp.sum
  apply AnalyticAt.fun_add
  · apply Finset.analyticAt_fun_sum
    intro n _
    exact (analyticAt_const (v := p.1 n)).mul (Real.analyticAt_cos.comp (hlin n))
  · apply Finset.analyticAt_fun_sum
    intro n _
    exact (analyticAt_const (v := p.2 n)).mul (Real.analyticAt_sin.comp (hlin ↑(n + 1)))

/-- The nonzero set of a nontrivial trace has full measure in a period. -/
theorem finite_trigEval_exceptions (p : TrigPoly) (hp : trigEval p ≠ 0) :
    (Set.Icc (0 : ℝ) (2 * Real.pi) \ Function.support (fun θ => (trigEval p θ) ^ 2)).Finite := by
  rcases (analyticOnNhd_trigEval p).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ with hz | hn
  · exact (hp (funext fun θ => hz (Set.mem_univ θ))).elim
  · apply isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin
    change ∀ᶠ θ in Filter.codiscreteWithin (Set.Icc (0 : ℝ) (2 * Real.pi)),
      (trigEval p θ) ^ 2 ≠ 0
    exact (hn.mono fun _ h => pow_ne_zero 2 h).filter_mono
      (Filter.codiscreteWithin_mono (Set.subset_univ _))

theorem mass_pos_of_trigEval_ne_zero {Γ : Set ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hpos : 0 < volume Γ)
    (p : TrigPoly) (hp : trigEval p ≠ 0) : 0 < bdryL2 Γ p := by
  let S := Function.support (fun θ => (trigEval p θ) ^ 2)
  let K := Set.Icc (0 : ℝ) (2 * Real.pi)
  have hsub : Γ ⊆ K := hΓ.trans Set.Ico_subset_Icc_self
  have hi : IntegrableOn (fun θ => (trigEval p θ) ^ 2) Γ volume :=
    ((analyticOnNhd_trigEval p).continuous.pow 2).integrableOn_Icc.mono_set hsub
  have hcover : Γ ⊆ (S ∩ Γ) ∪ (K \ S) := by
    intro θ hθ
    by_cases h : θ ∈ S
    · exact Or.inl ⟨h, hθ⟩
    · exact Or.inr ⟨hsub hθ, h⟩
  apply (mass_pos_iff_support Γ p hi).mpr
  calc
    0 < volume Γ := hpos
    _ ≤ volume ((S ∩ Γ) ∪ (K \ S)) := measure_mono hcover
    _ ≤ volume (S ∩ Γ) + volume (K \ S) := measure_union_le _ _
    _ = volume (S ∩ Γ) := by
      have hz : volume (K \ S) = 0 := (finite_trigEval_exceptions p hp).measure_zero volume
      rw [hz, add_zero]

theorem TrialInjective.transfer {k : ℕ} {Γ Δ : Set ℝ} {u : Fin (k + 1) → TrigPoly}
    (hu : TrialInjective Δ u) (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hpos : 0 < volume Γ) : TrialInjective Γ u := by
  intro c hc
  apply mass_pos_of_trigEval_ne_zero hΓ hpos
  intro hz
  have h := hu c hc
  simp [bdryL2, hz] at h

end SteklovOdd
