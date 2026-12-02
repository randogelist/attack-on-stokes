import ModifiedNSE.MonsterTheorem
import Mathlib.Analysis.Calculus.MeanValue

/-! A time modulus for each Fourier mode, uniform over the Galerkin cutoffs. -/

set_option autoImplicit false

namespace ModifiedNSE.CoefficientTimeControl
noncomputable section
open Set
open scoped BigOperators NNReal

variable {d : ℕ}

def symbolSize (k : Mode d) : ℝ := ∑ j : Fin d, ‖(k j : ℂ)‖

private theorem symbolSize_nonneg (k : Mode d) : 0 ≤ symbolSize k :=
  Finset.sum_nonneg (fun j _ => norm_nonneg _)

theorem dot_bound (v : Coeff d) (p k : Mode d)
    (hs : (∑ j : Fin d, (p j : ℂ) * v p j) = 0) :
    ‖∑ j : Fin d, v p j * ((k j - p j : ℤ) : ℂ)‖ ≤ Wiener.mass v p * symbolSize k := by
  have hz : (∑ j : Fin d, v p j * (p j : ℂ)) = 0 := by
    simpa only [mul_comm] using hs
  rw [show (∑ j : Fin d, v p j * ((k j - p j : ℤ) : ℂ)) =
      ∑ j : Fin d, v p j * (k j : ℂ) by
    simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, hz, sub_zero]]
  apply (norm_sum_le _ _).trans
  unfold Wiener.mass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun l _ => norm_nonneg (k l : ℂ)) (Finset.mem_univ j)) (norm_nonneg _)

private def forcingBound (A : ℝ) (k : Mode d) : ℝ :=
  A * ((symbolSize k * ‖((2 * Real.pi : ℝ) : ℂ)‖) * A)

private theorem forcingBound_nonneg {A : ℝ} (hA : 0 ≤ A) (k : Mode d) :
    0 ≤ forcingBound A k :=
  mul_nonneg hA (mul_nonneg (mul_nonneg (symbolSize_nonneg k) (norm_nonneg _)) hA)

private theorem transport_bound (N : ℕ) (v : Coeff d) (k : Mode d) (i : Fin d)
    (A : ℝ) (hA : 0 ≤ A)
    (hs : ∀ p, (∑ j : Fin d, (p j : ℂ) * v p j) = 0)
    (hcomp : ∀ q j, ‖v q j‖ ≤ A)
    (hmass : (∑ p ∈ unitModes d N, Wiener.mass v p) ≤ A) :
    ‖transportMode N v k i‖ ≤ forcingBound A k := by
  let b := ‖((2 * Real.pi : ℝ) : ℂ)‖
  have hb : 0 ≤ b := norm_nonneg _
  unfold transportMode
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ unitModes d N, Wiener.mass v p * ((symbolSize k * b) * A) := by
      apply Finset.sum_le_sum
      intro p _
      simp only [norm_mul, Complex.norm_I, mul_one]
      calc
        _ ≤ ((Wiener.mass v p * symbolSize k) * b) * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right (dot_bound v p k (hs p)) hb)
            (hcomp (k - p) i) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Wiener.mass_nonneg _ _) (symbolSize_nonneg k)) hb)
        _ = _ := by ring
    _ = (∑ p ∈ unitModes d N, Wiener.mass v p) * ((symbolSize k * b) * A) := by
      rw [Finset.sum_mul]
    _ ≤ forcingBound A k :=
      mul_le_mul_of_nonneg_right hmass (mul_nonneg (mul_nonneg (symbolSize_nonneg k) hb) hA)

/-- At and above the datum's viscosity threshold, each Galerkin mode is
Lipschitz on the whole forward half-line, with one constant for every cutoff. -/
theorem lipschitz_of_large (a : Physical.Field d) (ha : Periodic.Admissible a)
    (ν : ℝ) (hν : 0 ≤ ν) (hlarge : ViscosityUnion.viscosityThreshold a ≤ ν)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (k : Mode d) :
    ∃ K : ℝ≥0, ∀ (N : ℕ) (i : Fin d),
      LipschitzOnWith K (fun t : ℝ => g.coeff N t k i) (Ici 0) := by
  classical
  let A := ViscosityUnion.initialMoment a
  have hA : 0 ≤ A := ViscosityUnion.initialMoment_nonneg a
  let E := ‖((ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) : ℝ) : ℂ)‖
  have hE : 0 ≤ E := norm_nonneg _
  let B := forcingBound A k
  have hB : 0 ≤ B := forcingBound_nonneg hA k
  let K : ℝ≥0 := ⟨E * A + (B + (d : ℝ) * B), by positivity⟩
  refine ⟨K, ?_⟩
  intro N i
  by_cases hk : k ∈ unitModes d N
  · apply (convex_Ici (𝕜 := ℝ) (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun t ht => g.equation N t ht k hk i)
    intro t ht
    let v := g.coeff N t
    have hX : Wiener.X N (LatticeMoments.wienerWeight d) v ≤ A :=
      Wiener.uniform_X g (LatticeMoments.wienerWeight d) (LatticeMoments.weight_nonneg d)
        (LatticeMoments.weight_add_le d) hν hlarge (ViscosityUnion.initial_X_le a ha) N ht
    have hsum : (∑ p ∈ unitModes d N, Wiener.mass v p) ≤ A := by
      refine le_trans ?_ hX
      unfold Wiener.X
      apply Finset.sum_le_sum
      intro p _
      have hw : 1 ≤ LatticeMoments.wienerWeight d p := by
        unfold LatticeMoments.wienerWeight
        apply one_le_pow₀
        have hp : 0 ≤ ∑ j : Fin d, |(p j : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (Wiener.mass_nonneg v p)
    have hc (p : Mode d) (j : Fin d) : ‖v p j‖ ≤ A := by
      by_cases hp : p ∈ unitModes d N
      · have h₁ : ‖v p j‖ ≤ Wiener.mass v p :=
          Finset.single_le_sum (fun l _ => norm_nonneg (v p l)) (Finset.mem_univ j)
        exact h₁.trans ((Finset.single_le_sum (fun q _ => Wiener.mass_nonneg v q) hp).trans hsum)
      · rw [show v p j = 0 from g.support N t ht p hp j, norm_zero]
        exact hA
    have hforce (j : Fin d) : ‖transportMode N v k j‖ ≤ B :=
      transport_bound N v k j A hA (g.solenoidal N t ht) hc hsum
    have hforceSum : (∑ j : Fin d, ‖transportMode N v k j‖) ≤ (d : ℝ) * B := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hforce j))
    change ‖periodicGalerkinRhs ν N v k i‖ ≤ E * A + (B + (d : ℝ) * B)
    unfold periodicGalerkinRhs
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (hc k i) hE
    · exact (Wiener.leray_component_le k _ i).trans (add_le_add (hforce i) hforceSum)
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [g.support N s hs k hk i, g.support N t ht k hk i, dist_self]
    exact mul_nonneg K.property dist_nonneg

end
end ModifiedNSE.CoefficientTimeControl
