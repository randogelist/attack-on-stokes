import Spine.MinMax
import Spine.Moments
import Spine.Sector

/-! Composition of the determinant and sector estimates with the exact min–max. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- Only the reflected local inequality and the sector decompositions enter here.
The selected combination is still a literal finite trigonometric polynomial. -/
def SectorEstimate (m : ℕ) (Γ : Set ℝ) (p : TrigPoly) (F : ℝ → ℝ) (q : ℝ) : Prop :=
  ∃ width frac mass energy : Fin m → ℝ,
    bdryL2 Γ p = (∑ i, mass i) ∧
    dirichletEnergy p = (∑ i, energy i) ∧
    (∀ i, width i * F (frac i) ≤ q) ∧
    (∀ i, 0 ≤ energy i) ∧
    (∀ i, mass i ≤ (width i * F (frac i) / Real.pi) * energy i)

theorem lower_of_moving_sectors {k : ℕ} (hk : Odd k) {Γ : Set ℝ}
    {F : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hne : ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u)
    (hbd : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      BddAbove (trialValues Γ u))
    (hmove : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      ∃ A : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
        ContinuousOn A (Set.Icc 0 q) ∧
        (∀ i j, A q i j = A 0 (finRotate (k + 1) i) j) ∧
        ∀ z ∈ Set.Icc (0 : ℝ) q, ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
          (∀ i, ∑ j, A z i j * c j = 0) →
          SectorEstimate (k + 1) Γ (∑ j, c j • u j) F q) :
    Real.pi / q ≤ steklovEig k Γ := by
  apply steklovEig_lower hne hbd
  intro u hu
  obtain ⟨A, hA, hcycle, hsector⟩ := hmove u hu
  obtain ⟨z, hz, c, hc, hzero⟩ :=
    exists_zero_moments_of_row_cycle (Nat.succ_pos k) hk.add_one hq.le A hA hcycle
  obtain ⟨w, t, B, E, hB, hE, hcost, hpos, hlocal⟩ := hsector z hz c hc hzero
  refine ⟨c, hc, ?_⟩
  have hm := hu c hc
  rw [hB] at hm
  unfold trialQuot
  rw [hB, hE]
  exact sectorRayleigh Real.pi_pos hq hcost hpos hlocal hm

end SteklovOdd
