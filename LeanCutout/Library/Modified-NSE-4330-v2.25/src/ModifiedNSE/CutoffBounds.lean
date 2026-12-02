import ModifiedNSE.Dynamics

/-! Continuity and boundedness of the finite-cutoff Fourier charge from the
time derivative of each retained Galerkin coefficient. -/

set_option autoImplicit false

namespace ModifiedNSE.PeriodicGalerkinTower

open Set
open scoped BigOperators

variable {d : ℕ} {ν : ℝ} {a : Coeff d}

theorem spectralSquare_continuousOn (g : PeriodicGalerkinTower ν a) (N : ℕ) :
    ContinuousOn (fun t => spectralSquare (unitModes d N) (g.coeff N t)) (Ici 0) := by
  unfold spectralSquare
  apply continuousOn_finset_sum
  intro k hk
  apply continuousOn_finset_sum
  intro i _
  have hc : ContinuousOn (fun t => g.coeff N t k i) (Ici 0) := by
    intro t ht
    exact (g.equation N t ht k hk i).continuousWithinAt
  have hweight : Continuous (fun z : ℂ => frequencyWeight k * Complex.normSq z) :=
    continuous_const.mul Complex.continuous_normSq
  exact hweight.comp_continuousOn' hc

/-- The bound may depend on both the cutoff and the horizon. -/
theorem cutoff_bounded (g : PeriodicGalerkinTower ν a) (N : ℕ) (H : ℝ) :
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ H →
      spectralSquare (unitModes d N) (g.coeff N t) ≤ K := by
  have hc : ContinuousOn (fun t => spectralSquare (unitModes d N) (g.coeff N t))
      (Icc (0 : ℝ) H) :=
    (g.spectralSquare_continuousOn N).mono (fun _ ht => ht.1)
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) H)).bddAbove_image hc
  exact ⟨K, fun t ht htH => hK ⟨t, ⟨ht, htH⟩, rfl⟩⟩

end ModifiedNSE.PeriodicGalerkinTower
