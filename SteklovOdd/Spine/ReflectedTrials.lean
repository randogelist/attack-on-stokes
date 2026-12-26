import Spine.SectorPartition
import Spine.Concavity

/-! From the reflected first-mode inequality to the moving-sector hypothesis.
All cuts are built from the given boundary set, independently of the trial. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- The columns are integrals of the actual trial functions. For any vector
in the kernel the reflected inequality applies to its combined trace. -/
theorem moving_of_reflected {k : ℕ} (hk : 0 < k) {Γ : Set ℝ} {α : ℝ}
    (hα : 0 < α) (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    {F : ℝ → ℝ} {d s q : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hq : 0 < q)
    (hQ : ((k : ℝ) + 1) * q = 2 * Real.pi * (d + s * α))
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ d + s * t)
    (hr : ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) F p)
    (u : Fin (k + 1) → TrigPoly) :
    ∃ A : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      ContinuousOn A (Set.Icc 0 q) ∧
      (∀ i j, A q i j = A 0 (finRotate (k + 1) i) j) ∧
      ∀ z ∈ Set.Icc (0 : ℝ) q, ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
        (∀ i, ∑ j, A z i j * c j = 0) →
        SectorEstimate (k + 1) Γ (∑ j, c j • u j) F q := by
  have hi := diskDensity_integrable hm
  have hp := diskDensity_periodic Γ
  obtain ⟨X, hc, hx, _, hX, hstep⟩ :=
    exists_affine_cuts hd hs hi (diskDensity_range Γ) hp (diskDensity_integral hΓ hm hv hα) hQ
  let f (j : Fin (k + 1)) (x : ℝ) := diskDensity Γ x * trigEval (u j) x
  have hfi (j : Fin (k + 1)) : ∀ a b, IntervalIntegrable (f j) volume a b :=
    trialColumn_integrable hi (u j)
  have hfp (j : Fin (k + 1)) : Function.Periodic (f j) (2 * Real.pi) :=
    trialColumn_periodic hp (u j)
  refine ⟨cutMoments X q f, (continuous_cutMoments hc hfi).continuousOn,
    cutMoments_row_cycle hX hfp, ?_⟩
  intro z _ c _ hz
  let p : TrigPoly := ∑ j, c j • u j
  have hg : Continuous (fun x => (trigEval p x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous
  have hper : Function.Periodic (fun x => diskDensity Γ x * (trigEval p x) ^ 2)
      (2 * Real.pi) := by
    intro x
    exact congrArg₂ (· * ·) (hp x) (congrArg (fun r : ℝ => r ^ 2) (trigEval_periodic p x))
  refine sectorEstimate_of_cuts (p := p) hk hq hx hX (fun y => hstep y q hq) hF
    (diskDensity_mul_integrable hm hg) hper (diskDensity_bdryL2 hΓ hm p) (hr p) z ?_
  intro i
  unfold p
  rw [trialMoment_sum hi]
  exact hz i

end SteklovOdd
