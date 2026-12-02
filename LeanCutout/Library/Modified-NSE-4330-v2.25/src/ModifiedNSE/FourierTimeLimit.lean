import ModifiedNSE.FourierWindowEvolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Passing the Galerkin time equation to the same cofinal limit, including the initial time. -/

set_option autoImplicit false

namespace ModifiedNSE.GalerkinCoefficientLimit
noncomputable section
open Set Filter
open scoped Topology BigOperators

variable {d : ℕ} {ν : ℝ} {a₀ : Coeff d}

private theorem finite_rhs_continuous (g : PeriodicGalerkinTower ν a₀) (N : ℕ)
    (k : Mode d) (i : Fin d) :
    ContinuousOn (fun t => periodicGalerkinRhs ν N (g.coeff N t) k i) (Ici 0) := by
  classical
  have hc (p : Mode d) (j : Fin d) : ContinuousOn (fun t => g.coeff N t p j) (Ici 0) := by
    by_cases hp : p ∈ unitModes d N
    · exact fun t ht => (g.equation N t ht p hp j).continuousWithinAt
    · exact (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Ici 0)).congr
        (fun t ht => g.support N t ht p hp j)
  have htr (j : Fin d) : ContinuousOn (fun t => transportMode N (g.coeff N t) k j) (Ici 0) := by
    unfold transportMode
    apply continuousOn_finsetSum
    intro p _
    exact (((continuousOn_finsetSum Finset.univ (fun l _ =>
      (hc p l).mul continuousOn_const)).mul continuousOn_const).mul continuousOn_const).mul
        (hc (k - p) j)
  have hp : ContinuousOn (fun t => lerayMode k (transportMode N (g.coeff N t) k) i)
      (Ici 0) := by
    unfold lerayMode
    by_cases hk : k = 0
    · simp only [if_pos hk]
      exact (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Ici 0))
    · simp only [if_neg hk]
      exact (htr i).sub ((continuousOn_const.mul (continuousOn_finsetSum Finset.univ
        (fun j _ => continuousOn_const.mul (htr j)))).div_const _)
  exact (continuousOn_const.mul (hc k i)).sub hp

/-- Uniform convergence of the finite nonlinear right hand sides on each compact forward
window gives the untruncated right time derivative, including at the initial trace. -/
theorem hasDerivWithinAt_of_rhs_uniform (a : Physical.Field d) (ha : Periodic.Admissible a)
    (hν : 0 ≤ ν) (hlarge : ViscosityUnion.viscosityThreshold a ≤ ν)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (k : Mode d) (i : Fin d)
    (R : ℝ → ℂ) (hR : ∀ H : ℝ, 0 < H →
      TendstoUniformlyOn (fun N t => periodicGalerkinRhs ν N (g.coeff N t) k i) R
        (cutoffs : Filter ℕ) (Icc 0 H)) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => coeff g s k i) (R t) (Ici 0) t := by
  let f : ℝ → ℂ := fun s => coeff g s k i
  have heq : ∀ᶠ N in (cutoffs : Filter ℕ), ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r => g.coeff N r k i) (periodicGalerkinRhs ν N (g.coeff N s) k i)
        (Ici 0) s := by
    by_cases hk : k = 0
    · subst k
      apply Eventually.of_forall
      intro N s hs
      have hz (r : ℝ) (hr : 0 ≤ r) : g.coeff N r 0 i = 0 :=
        g.support N r hr 0 (by simp [unitModes]) i
      have hzero : periodicGalerkinRhs ν N (g.coeff N s) 0 i = 0 := by
        simp [periodicGalerkinRhs, lerayMode, hz s hs]
      rw [hzero]
      exact (hasDerivAt_const s (0 : ℂ)).hasDerivWithinAt.congr
        (fun r hr => hz r hr) (hz s hs)
    · filter_upwards [cutoffs_le_atTop (eventually_mem_unitModes hk)] with N hN
      exact fun s hs => g.equation N s hs k hN i
  have hpos (s : ℝ) (hs : 0 < s) : HasDerivAt f (R s) s := by
    let H := s + 1
    have hsH : s < H := lt_add_of_pos_right s zero_lt_one
    refine hasDerivAt_of_tendstoUniformlyOn (f := fun N r => g.coeff N r k i)
      (s := Ioo 0 H) isOpen_Ioo ((hR H (hs.trans hsH)).mono Ioo_subset_Icc_self) ?_ ?_ ⟨hs, hsH⟩
    · filter_upwards [heq] with N hN
      intro x hx
      exact (hN x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1)
    · intro x hx
      exact (physical_limit_of_large a ha hν hlarge g hx.1.le).1 k i
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    have hR₁ : ContinuousOn R (Icc (0 : ℝ) 1) :=
      (hR 1 zero_lt_one).continuousOn (Frequently.of_forall (fun N =>
        (finite_rhs_continuous g N k i).mono (fun _ hx => hx.1)))
    have hR₀ : ContinuousWithinAt R (Ici 0) 0 := by
      change Tendsto R (𝓝[≥] (0 : ℝ)) (𝓝 (R 0))
      rw [← nhdsWithin_Icc_eq_nhdsGE (show (0 : ℝ) < 1 from zero_lt_one)]
      exact hR₁ 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨K, hK⟩ := lipschitz_of_large a ha hν hlarge g k
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi (0 : ℝ))
    · exact fun s hs => (hpos s hs).differentiableAt.differentiableWithinAt
    · have hzero : (0 : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (le_refl (0 : ℝ))
      exact ((hK i).continuousOn 0 hzero).mono Ioi_subset_Ici_self
    · exact self_mem_nhdsWithin
    · apply (hR₀.mono Ioi_subset_Ici_self).tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hpos s hs).deriv.symm
  · exact (hpos t h).hasDerivWithinAt

/-- The common limiting coefficients solve the untruncated Fourier ODE at every
forward time and every frequency at the explicit viscosity of the initial datum. -/
theorem evolution (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    (k : Mode d) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => coeff g s k i)
      (FourierEvolutionLimit.rhs (Monster.viscosity a) (coeff g t) k i) (Ici 0) t :=
  hasDerivWithinAt_of_rhs_uniform a ha (Monster.viscosity_pos a).le
    (Monster.threshold_le_viscosity a) g k i
    (fun s => FourierEvolutionLimit.rhs (Monster.viscosity a) (coeff g s) k i)
    (fun H _ => FourierWindowEvolution.uniform_rhs a ha g k i H) t ht

end
end ModifiedNSE.GalerkinCoefficientLimit
