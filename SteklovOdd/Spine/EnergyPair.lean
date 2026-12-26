import Spine.TrialContinuity

/-! The symmetric Dirichlet form on the finite real trigonometric trials. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- Summing over the second trace keeps the frequency set fixed while
taking linear combinations of the first trace. -/
noncomputable def energyPair (p v : TrigPoly) : ℝ :=
  Real.pi *
    (v.1.sum (fun n a => (n : ℝ) * (a * p.1 n)) +
      v.2.sum (fun n b => ((n + 1 : ℕ) : ℝ) * (b * p.2 n)))

theorem energyPair_self (p : TrigPoly) :
    energyPair p p = dirichletEnergy p := by
  simp only [energyPair, dirichletEnergy, Finsupp.sum, pow_two]

theorem energyPair_comm (p v : TrigPoly) :
    energyPair p v = energyPair v p := by
  have h (f g : ℕ →₀ ℝ) (w : ℕ → ℝ) :
      f.sum (fun n a => w n * (a * g n)) = g.sum (fun n a => w n * (a * f n)) := by
    refine Finsupp.sum_congr_of_eq_on_union ?_ ?_ ?_
    · intro n _
      rw [mul_comm (f n) (g n)]
    · simp
    · simp
  unfold energyPair
  rw [h v.1 p.1 (fun n => (n : ℝ)), h v.2 p.2 (fun n => ((n + 1 : ℕ) : ℝ))]

theorem energyPair_sum {k : ℕ} (u : Fin (k + 1) → TrigPoly) (c : Fin (k + 1) → ℝ)
    (v : TrigPoly) :
    energyPair (∑ j, c j • u j) v = ∑ j, c j * energyPair (u j) v := by
  have h (P : TrigPoly →ₗ[ℝ] (ℕ →₀ ℝ)) (f : ℕ →₀ ℝ) (w : ℕ → ℝ) :
      f.sum (fun n a => w n * (a * P (∑ j, c j • u j) n)) =
        ∑ j, c j * f.sum (fun n a => w n * (a * P (u j) n)) := by
    simp only [Finsupp.sum, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [mul_left_comm (f n) (c j), mul_left_comm (w n) (c j)]
  have h₁ := h (LinearMap.fst ℝ _ _) v.1 (fun n => (n : ℝ))
  have h₂ := h (LinearMap.snd ℝ _ _) v.2 (fun n => ((n + 1 : ℕ) : ℝ))
  simp only [LinearMap.fst_apply, LinearMap.snd_apply] at h₁ h₂
  unfold energyPair
  rw [h₁, h₂, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← mul_add, mul_left_comm]

end SteklovOdd
