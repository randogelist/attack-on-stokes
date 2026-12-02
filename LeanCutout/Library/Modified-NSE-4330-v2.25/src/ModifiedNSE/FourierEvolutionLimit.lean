import ModifiedNSE.GalerkinCoefficientLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-! Passage from the cutoff transport convolution to its full Fourier series. -/

set_option autoImplicit false

namespace ModifiedNSE.FourierEvolutionLimit
noncomputable section
open Filter
open scoped Topology BigOperators

variable {d : ℕ}

private theorem weight_one_le (m : ℕ) (k : Mode d) : 1 ≤ LatticeMoments.wienerWeight m k := by
  unfold LatticeMoments.wienerWeight
  apply one_le_pow₀
  have hn : 0 ≤ ∑ j : Fin d, |(k j : ℝ)| := Finset.sum_nonneg fun j _ => abs_nonneg _
  linarith

/-- The reciprocal of the inhomogeneous lattice weight of order d+1 is summable. -/
theorem inverse_weight_summable (d : ℕ) :
    Summable (fun p : Mode d => (LatticeMoments.wienerWeight (d + 1) p)⁻¹) := by
  let w := fun p : Mode d => LatticeMoments.wienerWeight (d + 1) p
  have hw (p : Mode d) : 0 < w p := zero_lt_one.trans_le (weight_one_le _ _)
  let b := fun p : Mode d => (((w p)⁻¹ : ℝ) : ℂ)
  have hb (p : Mode d) : ‖b p‖ = (w p)⁻¹ := by
    rw [show b p = (((w p)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hw p))]
  have hsum := LatticeMoments.moment_summable_of_power_bound b 0 ((d : ℝ) + 1) (by
    intro p
    simp only [Nat.zero_add, hb]
    have hpoint (j : Fin d) : |(p j : ℝ)| ^ (d + 1) ≤ w p := by
      change _ ≤ (1 + ∑ i : Fin d, |(p i : ℝ)|) ^ (d + 1)
      apply pow_le_pow_left₀ (abs_nonneg _)
      have hj : |(p j : ℝ)| ≤ ∑ i : Fin d, |(p i : ℝ)| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (p i : ℝ)) (Finset.mem_univ j)
      linarith
    have htot : (∑ j : Fin d, |(p j : ℝ)| ^ (d + 1)) ≤ (d : ℝ) * w p := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j))
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (hw p)).mpr
    have h1 : 1 ≤ w p := weight_one_le _ _
    linarith only [htot, h1])
  simpa only [hb, LatticeMoments.wienerWeight, pow_zero, one_mul, w] using hsum

def term (v : Coeff d) (k : Mode d) (i : Fin d) (p : Mode d) : ℂ :=
  (∑ j : Fin d, v p j * ((k j - p j : ℤ) : ℂ)) *
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I * v (k - p) i

def transport (v : Coeff d) (k : Mode d) (i : Fin d) : ℂ := ∑' p, term v k i p

def rhs (ν : ℝ) (v : Coeff d) (k : Mode d) (i : Fin d) : ℂ :=
  -((ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) : ℝ) : ℂ) * v k i -
    lerayMode k (transport v k) i

theorem transport_eq_cutoff {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : Mode d) (i : Fin d) :
    transport (g.coeff N t) k i = transportMode N (g.coeff N t) k i := by
  classical
  change (∑' p, term (g.coeff N t) k i p) = ∑ p ∈ unitModes d N, term (g.coeff N t) k i p
  apply tsum_eq_sum
  intro p hp
  simp [term, g.support N t ht p hp]

/-- The nonlinear convolution has a single summable majorant for all
Galerkin cutoffs, towers, and forward times at a fixed output mode. -/
theorem exists_transport_majorant (a : Physical.Field d) (ha : Periodic.Admissible a) (k : Mode d) :
    ∃ D : Mode d → ℝ, Summable D ∧
      ∀ (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a)) (N : ℕ) (t : ℝ),
        0 ≤ t → ∀ (i : Fin d) (p : Mode d), ‖term (g.coeff N t) k i p‖ ≤ D p := by
  classical
  let w := fun p : Mode d => LatticeMoments.wienerWeight (d + 1) p
  obtain ⟨B, hB, hX⟩ := AllOrderMoments.all_orders a ha (d + 1)
  let K := CoefficientTimeControl.symbolSize k
  let b := ‖((2 * Real.pi : ℝ) : ℂ)‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => norm_nonneg (k j : ℂ)
  have hb : 0 ≤ b := norm_nonneg _
  let C := ((B * K) * b) * B
  refine ⟨fun p => C * (w p)⁻¹, (inverse_weight_summable d).mul_left C, ?_⟩
  intro g N t ht i p
  let v := fun n : ℕ => g.coeff n t
  have hwm (N : ℕ) (p : Mode d) : w p * Wiener.mass (v N) p ≤ B := by
    have h := GalerkinCoefficientLimit.partialMoment_le_X g N ht w
      (LatticeMoments.weight_nonneg (d + 1)) {p}
    simpa only [Finset.sum_singleton] using h.trans (hX g N t ht)
  have hmass (N : ℕ) (p : Mode d) : Wiener.mass (v N) p ≤ B * (w p)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (zero_lt_one.trans_le (weight_one_le (d + 1) p))).mpr
    simpa only [mul_comm] using hwm N p
  have hc (N : ℕ) (p : Mode d) (j : Fin d) : ‖v N p j‖ ≤ B :=
    (show ‖v N p j‖ ≤ Wiener.mass (v N) p from
      Finset.single_le_sum (fun l _ => norm_nonneg (v N p l)) (Finset.mem_univ j)).trans
        ((le_mul_of_one_le_left (Wiener.mass_nonneg _ _) (weight_one_le (d + 1) p)).trans (hwm N p))
  simp only [term, norm_mul, Complex.norm_I, mul_one]
  have hd := CoefficientTimeControl.dot_bound (v N) p k (g.solenoidal N t ht p)
  calc
    _ ≤ ((Wiener.mass (v N) p * K) * b) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_right hd hb) (hc N (k - p) i) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (Wiener.mass_nonneg _ _) hK) hb)
    _ ≤ (((B * (w p)⁻¹) * K) * b) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hmass N p) hK) hb) hB
    _ = _ := by dsimp only [C]; ring

theorem term_majorant (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a)) (k : Mode d) (i : Fin d) :
    ∃ D : Mode d → ℝ, Summable D ∧ (∀ p, 0 ≤ D p) ∧ ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
      ∀ p, ‖term (g.coeff N t) k i p‖ ≤ D p := by
  obtain ⟨D, hD, hb⟩ := exists_transport_majorant a ha k
  exact ⟨D, hD, fun p => (norm_nonneg _).trans (hb g 0 0 le_rfl i p),
    fun N t ht p => hb g N t ht i p⟩

/-- The limiting nonlinear convolution is absolutely convergent, and every
Galerkin transport coefficient converges to it along the common cofinal filter. -/
theorem transport_limit (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) (k : Mode d) (i : Fin d) :
    Summable (fun p => ‖term (GalerkinCoefficientLimit.coeff g t) k i p‖) ∧
    Tendsto (fun N => transportMode N (g.coeff N t) k i)
      (GalerkinCoefficientLimit.cutoffs : Filter ℕ) (𝓝 (transport (GalerkinCoefficientLimit.coeff g t) k i)) := by
  classical
  let v := fun N : ℕ => g.coeff N t
  let u := GalerkinCoefficientLimit.coeff g t
  let F := (GalerkinCoefficientLimit.cutoffs : Filter ℕ)
  obtain ⟨D, hsum, _, hb⟩ := term_majorant a ha g k i
  have hdom (N : ℕ) (p : Mode d) : ‖term (v N) k i p‖ ≤ D p := hb N t ht p
  have hconv := (GalerkinCoefficientLimit.physical_limit_of_large a ha (Monster.viscosity_pos a).le
    (Monster.threshold_le_viscosity a) g ht).1
  have hterm (p : Mode d) : Tendsto (fun N => term (v N) k i p) F (𝓝 (term u k i p)) := by
    exact (((tendsto_finsetSum Finset.univ (fun j _ =>
      (hconv p j).mul_const (((k j - p j : ℤ) : ℂ)))).mul_const
        ((2 * Real.pi : ℝ) : ℂ)).mul_const Complex.I).mul (hconv (k - p) i)
  refine ⟨Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p =>
      le_of_tendsto' (hterm p).norm (fun N => hdom N p)) hsum, ?_⟩
  have hh : Tendsto (fun N => ∑' p : Mode d, term (v N) k i p) F (𝓝 (transport u k i)) :=
    tendsto_tsum_of_dominated_convergence hsum hterm (Eventually.of_forall hdom)
  exact hh.congr' (Eventually.of_forall (fun N => transport_eq_cutoff g N ht k i))

/-- At each fixed time and mode the projected Galerkin vector field tends to
the full Fourier Navier–Stokes vector field evaluated at the limiting coefficients. -/
theorem rhs_limit (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) (k : Mode d) (i : Fin d) :
    Tendsto (fun N => periodicGalerkinRhs (Monster.viscosity a) N (g.coeff N t) k i)
      (GalerkinCoefficientLimit.cutoffs : Filter ℕ)
      (𝓝 (rhs (Monster.viscosity a) (GalerkinCoefficientLimit.coeff g t) k i)) := by
  classical
  have hc := (GalerkinCoefficientLimit.physical_limit_of_large a ha (Monster.viscosity_pos a).le
    (Monster.threshold_le_viscosity a) g ht).1
  have htr (j : Fin d) := (transport_limit a ha g ht k j).2
  unfold periodicGalerkinRhs rhs
  apply ((hc k i).const_mul _).sub
  by_cases hk : k = 0
  · simpa only [lerayMode, if_pos hk, Pi.zero_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ))
        (GalerkinCoefficientLimit.cutoffs : Filter ℕ) (𝓝 0))
  · simp only [lerayMode, if_neg hk]
    exact (htr i).sub (((tendsto_finsetSum Finset.univ (fun j _ =>
      (htr j).const_mul (k j : ℂ))).const_mul (k i : ℂ)).div_const _)

end
end ModifiedNSE.FourierEvolutionLimit
