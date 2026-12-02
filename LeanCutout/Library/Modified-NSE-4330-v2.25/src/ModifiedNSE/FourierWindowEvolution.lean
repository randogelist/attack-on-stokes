import ModifiedNSE.FourierEvolutionLimit
import Mathlib.Topology.ContinuousMap.Compact

/-! The nonlinear Fourier equations converge uniformly in time on compact forward windows. -/

set_option autoImplicit false

namespace ModifiedNSE.FourierWindowEvolution
noncomputable section

open Filter Set
open scoped Topology BigOperators

variable {d : ℕ} {W : Type*} [TopologicalSpace W]

private def termCurve (c : Mode d → Fin d → C(W, ℂ))
    (k : Mode d) (i : Fin d) (p : Mode d) : C(W, ℂ) :=
  (∑ j, c p j * ContinuousMap.const W (((k j - p j : ℤ) : ℂ))) *
    ContinuousMap.const W ((2 * Real.pi : ℝ) : ℂ) *
    ContinuousMap.const W Complex.I * c (k - p) i

private theorem termCurve_apply (c : Mode d → Fin d → C(W, ℂ)) (k : Mode d)
    (i : Fin d) (p : Mode d) (x : W) :
    termCurve c k i p x = FourierEvolutionLimit.term (fun q j => c q j x) k i p := by
  simp only [termCurve, FourierEvolutionLimit.term, ContinuousMap.mul_apply,
    ContinuousMap.sum_apply, ContinuousMap.const_apply]

private def projectedCurve (k : Mode d) (z : Fin d → C(W, ℂ)) (i : Fin d) : C(W, ℂ) := by
  classical
  exact if k = 0 then 0 else z i - ContinuousMap.const W (k i : ℂ) *
    (∑ j, ContinuousMap.const W (k j : ℂ) * z j) * ContinuousMap.const W (latticeSq k : ℂ)⁻¹

private theorem projectedCurve_apply (k : Mode d) (z : Fin d → C(W, ℂ)) (i : Fin d) (x : W) :
    projectedCurve k z i x = lerayMode k (fun j => z j x) i := by
  classical
  by_cases hk : k = 0 <;>
    simp [projectedCurve, lerayMode, hk, ContinuousMap.sum_apply, div_eq_mul_inv]

/-- At the explicit witness viscosity the actual Galerkin vector fields converge in
the uniform topology on each compact forward time interval to the full projected RHS. -/
theorem uniform_rhs (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    (k : Mode d) (i : Fin d) (H : ℝ) :
    TendstoUniformlyOn (fun N t => periodicGalerkinRhs (Monster.viscosity a) N (g.coeff N t) k i)
      (fun t => FourierEvolutionLimit.rhs (Monster.viscosity a) (GalerkinCoefficientLimit.coeff g t) k i)
      (GalerkinCoefficientLimit.cutoffs : Filter ℕ) (Icc 0 H) := by
  classical
  let W := Icc (0 : ℝ) H
  letI : CompactSpace W := isCompact_iff_compactSpace.mp isCompact_Icc
  let F := (GalerkinCoefficientLimit.cutoffs : Filter ℕ)
  let ν := Monster.viscosity a
  have hν : 0 ≤ ν := (Monster.viscosity_pos a).le
  have hl : ViscosityUnion.viscosityThreshold a ≤ ν := Monster.threshold_le_viscosity a
  have hN (q : Mode d) := (CoefficientTimeControl.lipschitz_of_large a ha ν hν hl g q).choose_spec
  have hL (q : Mode d) := (GalerkinCoefficientLimit.lipschitz_of_large a ha hν hl g q).choose_spec
  let cN (N : ℕ) (q : Mode d) (j : Fin d) : C(W, ℂ) :=
    ⟨fun t => g.coeff N t.val q j, continuousOn_iff_continuous_domRestrict.mp
      ((hN q N j).continuousOn.mono Icc_subset_Ici_self)⟩
  let c (q : Mode d) (j : Fin d) : C(W, ℂ) :=
    ⟨fun t => GalerkinCoefficientLimit.coeff g t.val q j,
      continuousOn_iff_continuous_domRestrict.mp ((hL q j).continuousOn.mono Icc_subset_Ici_self)⟩
  have hc (q : Mode d) (j : Fin d) : Tendsto (fun N => cN N q j) F (𝓝 (c q j)) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp
        (GalerkinCoefficientLimit.uniform_on_window a ha hν hl g q j H))
  let S (N : ℕ) (j : Fin d) : C(W, ℂ) := ∑ p ∈ unitModes d N, termCurve (cN N) k j p
  let L (j : Fin d) : C(W, ℂ) := ∑' p : Mode d, termCurve c k j p
  have htr (j : Fin d) : Tendsto (fun N => S N j) F (𝓝 (L j)) := by
    obtain ⟨D, hD, hDn, hb⟩ := FourierEvolutionLimit.term_majorant a ha g k j
    have hterm (p : Mode d) :
        Tendsto (fun N => termCurve (cN N) k j p) F (𝓝 (termCurve c k j p)) := by
      unfold termCurve
      exact (((tendsto_finsetSum Finset.univ (fun l _ =>
        (hc p l).mul_const (ContinuousMap.const W (((k l - p l : ℤ) : ℂ))))).mul_const
          (ContinuousMap.const W ((2 * Real.pi : ℝ) : ℂ))).mul_const
            (ContinuousMap.const W Complex.I)).mul (hc (k - p) j)
    have hbound (N : ℕ) (p : Mode d) : ‖termCurve (cN N) k j p‖ ≤ D p := by
      apply (ContinuousMap.norm_le _ (hDn p)).mpr
      intro t
      rw [termCurve_apply]
      exact hb N t.val t.property.1 p
    have hh : Tendsto (fun N => ∑' p, termCurve (cN N) k j p) F (𝓝 (L j)) :=
      tendsto_tsum_of_dominated_convergence hD hterm (Eventually.of_forall hbound)
    apply hh.congr'
    apply Eventually.of_forall
    intro N
    apply tsum_eq_sum
    intro p hp
    ext t
    rw [termCurve_apply]
    change FourierEvolutionLimit.term (g.coeff N t.val) k j p = 0
    simp [FourierEvolutionLimit.term, g.support N t.val t.property.1 p hp]
  have hP : Tendsto (fun N => projectedCurve k (S N) i) F (𝓝 (projectedCurve k L i)) := by
    by_cases hk : k = 0
    · simpa only [projectedCurve, if_pos hk] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : C(W, ℂ))) F (𝓝 0))
    · simp only [projectedCurve, if_neg hk]
      exact (htr i).sub (((tendsto_finsetSum Finset.univ
        (fun j _ => (htr j).const_mul (ContinuousMap.const W (k j : ℂ)))).const_mul
          (ContinuousMap.const W (k i : ℂ))).mul_const _)
  let visc : C(W, ℂ) := ContinuousMap.const W (-((ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) : ℝ) : ℂ))
  let R (N : ℕ) : C(W, ℂ) := visc * cN N k i - projectedCurve k (S N) i
  let r : C(W, ℂ) := visc * c k i - projectedCurve k L i
  have hR : Tendsto R F (𝓝 r) := ((hc k i).const_mul visc).sub hP
  have hRval (N : ℕ) (t : W) : R N t = periodicGalerkinRhs ν N (g.coeff N t.val) k i := by
    have hsum : (fun j => S N j t) = transportMode N (g.coeff N t.val) k := by
      funext j
      calc
        S N j t = ∑ p ∈ unitModes d N, termCurve (cN N) k j p t :=
          ContinuousMap.sum_apply (unitModes d N) (termCurve (cN N) k j) t
        _ = ∑ p ∈ unitModes d N, FourierEvolutionLimit.term (g.coeff N t.val) k j p :=
          Finset.sum_congr rfl (fun p _ => termCurve_apply (cN N) k j p t)
        _ = _ := rfl
    change visc t * cN N k i t - projectedCurve k (S N) i t =
      visc t * cN N k i t - lerayMode k (transportMode N (g.coeff N t.val) k) i
    rw [projectedCurve_apply, hsum]
  have hrval (t : W) : r t = FourierEvolutionLimit.rhs ν (GalerkinCoefficientLimit.coeff g t.val) k i := by
    have h := hR.eval_const t
    have hz : Tendsto (fun N => periodicGalerkinRhs ν N (g.coeff N t.val) k i) F (𝓝 (r t)) :=
      h.congr' (Eventually.of_forall (fun N => hRval N t))
    exact tendsto_nhds_unique hz (FourierEvolutionLimit.rhs_limit a ha g t.property.1 k i)
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hR
  change TendstoUniformly (fun N (t : W) => periodicGalerkinRhs ν N (g.coeff N t.val) k i)
    (fun t : W => FourierEvolutionLimit.rhs ν (GalerkinCoefficientLimit.coeff g t.val) k i) F
  change TendstoUniformly (fun N (t : W) => R N t) (fun t : W => r t) F at hu
  rw [show (fun N (t : W) => R N t) =
      (fun N (t : W) => periodicGalerkinRhs ν N (g.coeff N t.val) k i) from
    funext (fun N => funext (hRval N))] at hu
  rw [show (fun t : W => r t) =
      (fun t : W => FourierEvolutionLimit.rhs ν (GalerkinCoefficientLimit.coeff g t.val) k i) from
    funext hrval] at hu
  exact hu

end
end ModifiedNSE.FourierWindowEvolution
