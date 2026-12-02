import ModifiedNSE.FourierRapid
import ModifiedNSE.PhysicalLimitMean
import ModifiedNSE.PhysicalFourierDerivatives

/-! The mean-zero pressure of the actual limiting transport, in any finite dimension. -/

set_option autoImplicit false

namespace ModifiedNSE.PhysicalPressure
noncomputable section
open MeasureTheory
open scoped BigOperators ContDiff
open PhysicalFourierSynthesis (scalar derivativeSymbol)
open FourierEvolutionLimit (term transport rhs)

variable {d : ℕ}

/-- Fourier solution of the pressure Poisson equation in the unit-period convention. -/
def pressureCoeff (z : Coeff d) (k : Mode d) : ℂ :=
  (Complex.I / ((2 * Real.pi : ℝ) : ℂ)) *
    ∑ j : Fin d, ((k j : ℂ) / (latticeSq k : ℂ)) * z k j

theorem pressureCoeff_zero (z : Coeff d) : pressureCoeff z 0 = 0 := by
  simp [pressureCoeff]

private theorem lattice_nonneg (k : Mode d) : 0 ≤ latticeSq k :=
  Finset.sum_nonneg fun i _ => sq_nonneg (k i)

private theorem lattice_ne_zero {k : Mode d} (hk : k ≠ 0) : latticeSq k ≠ 0 := by
  intro hz
  apply hk
  funext i
  have hle : (k i) ^ 2 ≤ latticeSq k :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  rw [hz] at hle
  change k i = 0
  nlinarith [sq_nonneg (k i)]

private theorem coord_le_lattice (k : Mode d) (j : Fin d) :
    |(k j : ℝ)| ≤ (latticeSq k : ℝ) := by
  have h : |k j| ≤ (k j) ^ 2 := by
    simpa only [sq_abs] using Int.le_self_sq |k j|
  have hsum : (k j) ^ 2 ≤ latticeSq k :=
    Finset.single_le_sum (fun l _ => sq_nonneg (k l)) (Finset.mem_univ j)
  exact_mod_cast h.trans hsum

theorem ratio_bound (k : Mode d) (j : Fin d) :
    ‖(k j : ℂ) / (latticeSq k : ℂ)‖ ≤ 1 := by
  by_cases hz : latticeSq k = 0
  · simp [hz]
  have hp : 0 < latticeSq k := lt_of_le_of_ne (lattice_nonneg k) (Ne.symm hz)
  have hr : 0 < (latticeSq k : ℝ) := by exact_mod_cast hp
  rw [norm_div, Complex.norm_intCast, Complex.norm_intCast, abs_of_pos hr]
  exact (div_le_one hr).mpr (coord_le_lattice k j)

theorem pressureCoeff_bound (z : Coeff d) (k : Mode d) :
    ‖pressureCoeff z k‖ ≤ ‖Complex.I / ((2 * Real.pi : ℝ) : ℂ)‖ * Wiener.mass z k := by
  unfold pressureCoeff
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  unfold Wiener.mass
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (ratio_bound k j) (norm_nonneg (z k j))

/-- Every spatial Fourier moment of the transport controls the same pressure moment. -/
theorem pressureCoeff_moments (z : Coeff d) (m : ℕ)
    (hz : ∀ i, Summable (fun k => LatticeMoments.wienerWeight m k * ‖z k i‖)) :
    Summable (fun k => LatticeMoments.wienerWeight m k * ‖pressureCoeff z k‖) := by
  let C := ‖Complex.I / ((2 * Real.pi : ℝ) : ℂ)‖
  have hsum : Summable (fun k : Mode d => ∑ i : Fin d, LatticeMoments.wienerWeight m k * ‖z k i‖) :=
    summable_sum (fun i _ => hz i)
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (LatticeMoments.weight_nonneg _ _) (norm_nonneg _))
    _ (hsum.mul_left C)
  intro k
  calc
    _ ≤ LatticeMoments.wienerWeight m k * (C * Wiener.mass z k) :=
      mul_le_mul_of_nonneg_left (pressureCoeff_bound z k) (LatticeMoments.weight_nonneg _ _)
    _ = _ := by rw [← Finset.mul_sum]; unfold Wiener.mass; ring

theorem pressureCoeff_reality (z : Coeff d) (hz : FiniteDynamics.RealSymmetric z) (k : Mode d) :
    pressureCoeff z (-k) = star (pressureCoeff z k) := by
  have hn : latticeSq (-k) = latticeSq k := by simp [latticeSq]
  have hs (j : Fin d) : z (-k) j = star (z k j) := hz k j
  simp only [pressureCoeff, hn, Pi.neg_apply, Int.cast_neg, hs, Complex.star_def,
    map_mul, map_div₀, map_sum, map_intCast, Complex.conj_ofReal, Complex.conj_I,
    neg_div, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem transport_reality (v : Coeff d) (hv : FiniteDynamics.RealSymmetric v) :
    FiniteDynamics.RealSymmetric (transport v) := by
  intro k i
  have hterm (p : Mode d) : term v (-k) i (-p) = star (term v k i p) := by
    have hsub : -k - -p = -(k - p) := by abel
    have hsum : (∑ j : Fin d, v (-p) j * (((-k) j - (-p) j : ℤ) : ℂ)) =
        -star (∑ j : Fin d, v p j * ((k j - p j : ℤ) : ℂ)) := by
      rw [star_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hv p j]
      simp only [Pi.neg_apply, Int.cast_sub, Int.cast_neg, star_mul, star_sub, star_intCast]
      ring
    dsimp only [term]
    rw [hsub, hsum, hv]
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  change (∑' p, term v (-k) i p) = star (∑' p, term v k i p)
  calc
    _ = ∑' p, term v (-k) i (-p) := ((Equiv.neg (Mode d)).tsum_eq (term v (-k) i)).symm
    _ = ∑' p, star (term v k i p) := tsum_congr hterm
    _ = _ := (Complex.conj_tsum _).symm

theorem transport_zero (v : Coeff d) (hv : FiniteDynamics.Solenoidal v) (i : Fin d) :
    transport v 0 i = 0 := by
  have hz (p : Mode d) : (∑ j : Fin d, v p j * (p j : ℂ)) = 0 := by
    simpa only [mul_comm] using hv p
  simp [transport, term, Finset.sum_neg_distrib, hz]

/-- At zero the pressure is normalized and the transport has zero mean.
At nonzero modes its gradient cancels the longitudinal part of the convection. -/
theorem leray_recovery (z : Coeff d) (h0 : ∀ j, z 0 j = 0) (k : Mode d) (i : Fin d) :
    z k i + derivativeSymbol i k * pressureCoeff z k = lerayMode k (z k) i := by
  by_cases hk : k = 0
  · subst k
    simp [lerayMode, pressureCoeff_zero, h0]
  have hd : (latticeSq k : ℂ) ≠ 0 := by exact_mod_cast lattice_ne_zero hk
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    change ((2 * Real.pi : ℝ) : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos))
  have hsym : derivativeSymbol i k = c * Complex.I * (k i : ℂ) := by
    simp only [derivativeSymbol, c, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hsum : (∑ j : Fin d, ((k j : ℂ) / (latticeSq k : ℂ)) * z k j) =
      (∑ j : Fin d, (k j : ℂ) * z k j) / (latticeSq k : ℂ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsym]
  simp only [pressureCoeff, lerayMode, if_neg hk, hsum]
  change z k i + c * Complex.I * (k i : ℂ) *
    (Complex.I / c * ((∑ j : Fin d, (k j : ℂ) * z k j) / (latticeSq k : ℂ))) = _
  calc
    _ = z k i + (Complex.I ^ 2) * ((k i : ℂ) * (∑ j : Fin d, (k j : ℂ) * z k j) /
        (latticeSq k : ℂ)) := by field_simp [hc, hd] <;> ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- Unprojected Fourier momentum equation with the reconstructed pressure. -/
theorem mode_balance (ν : ℝ) (v : Coeff d) (hv : FiniteDynamics.Solenoidal v)
    (k : Mode d) (i : Fin d) :
    rhs ν v k i + transport v k i + derivativeSymbol i k * pressureCoeff (transport v) k =
      -((ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) : ℝ) : ℂ) * v k i := by
  unfold rhs
  rw [add_assoc, leray_recovery _ (transport_zero v hv)]
  ring

/-- Real physical pressure of the Galerkin limit. -/
def pressure {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) : Periodic.Pressure d :=
  fun t x => (scalar (pressureCoeff (transport (GalerkinCoefficientLimit.coeff g t))) x).re

private theorem transport_moments (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (i : Fin d) :
    Summable (fun k => LatticeMoments.wienerWeight m k *
      ‖transport (GalerkinCoefficientLimit.coeff g t) k i‖) := by
  have h := FourierRapid.rapid_limit a ha g
  exact FourierRapid.rapid_summable (FourierRapid.rapid_bilinear h h) m ht i

theorem slice_moments (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    Summable (fun k => LatticeMoments.wienerWeight m k *
      ‖pressureCoeff (transport (GalerkinCoefficientLimit.coeff g t)) k‖) :=
  pressureCoeff_moments _ m (transport_moments a ha g ht m)

theorem spatial_smooth (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x : Periodic.Space d => pressure g t (Periodic.quotientPoint x)) :=
  Complex.reCLM.contDiff.comp (PhysicalFourierSynthesis.scalar_contDiff _ (slice_moments a ha g ht))

theorem mean_zero (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) : (∫ x, pressure g t x) = 0 := by
  let b := pressureCoeff (transport (GalerkinCoefficientLimit.coeff g t))
  have hb : Summable (fun k => ‖b k‖) := by
    simpa only [b, LatticeMoments.wienerWeight, pow_zero, one_mul] using slice_moments a ha g ht 0
  have hint := (PhysicalLimitVelocity.scalar_continuous hb).integrable_of_hasCompactSupport
    (μ := (volume : Measure (Periodic.Torus d))) (HasCompactSupport.of_compactSpace _)
  calc
    _ = (∫ x : Periodic.Torus d, scalar b x).re := Complex.reCLM.integral_comp_comm hint
    _ = 0 := by rw [PhysicalLimitVelocity.scalar_mean_zero hb (pressureCoeff_zero _), Complex.zero_re]

theorem gradient_component (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) (j : Fin d) (x : Periodic.Torus d) :
    Periodic.coordinateDerivative (pressure g t) j x =
      (scalar (fun k => derivativeSymbol j k * pressureCoeff
        (transport (GalerkinCoefficientLimit.coeff g t)) k) x).re :=
  PhysicalFourierSynthesis.coordinateDerivative_scalar _ (slice_moments a ha g ht) j x

/-- The normalized pressure coefficients of the limiting real velocity have
the conjugate symmetry required for real Fourier synthesis. -/
theorem reality (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) (k : Mode d) :
    pressureCoeff (transport (GalerkinCoefficientLimit.coeff g t)) (-k) =
      star (pressureCoeff (transport (GalerkinCoefficientLimit.coeff g t)) k) := by
  have hco := (GalerkinCoefficientLimit.physical_limit_of_large a ha
    (Monster.viscosity_pos a).le (Monster.threshold_le_viscosity a) g ht).1
  exact pressureCoeff_reality _ (transport_reality _ (GalerkinCoefficientLimit.coeff_constraints g ht hco).1) k

private theorem laplacian_symbol (ν : ℝ) (v : Coeff d) (k : Mode d) (i : Fin d) :
    -((ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) : ℝ) : ℂ) * v k i =
      (ν : ℂ) * ∑ j : Fin d, derivativeSymbol j k * (derivativeSymbol j k * v k i) := by
  have hd (j : Fin d) :
      derivativeSymbol j k * (derivativeSymbol j k * v k i) =
        (-((2 * (Real.pi : ℂ)) ^ 2) * v k i) * ((k j : ℂ) ^ 2) := by
    unfold derivativeSymbol
    calc
      _ = (((2 * (Real.pi : ℂ)) ^ 2 * v k i) * ((k j : ℂ) ^ 2)) * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  simp only [hd, ← Finset.mul_sum]
  have hs : (latticeSq k : ℂ) = ∑ j : Fin d, (k j : ℂ) ^ 2 := by
    simp [latticeSq]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_ofNat, ← hs]
  ring

/-- In physical space the full nonlinear transport and pressure gradient
balance the Laplacian and the synthesis of the Fourier time derivative. -/
theorem synthesized_momentum (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d) (x : Periodic.Torus d) :
    (scalar (fun k => rhs (Monster.viscosity a) (GalerkinCoefficientLimit.coeff g t) k i) x).re +
      (scalar (fun k => transport (GalerkinCoefficientLimit.coeff g t) k i) x).re +
      Periodic.coordinateDerivative (pressure g t) i x =
    Monster.viscosity a * ∑ j : Fin d, Periodic.coordinateDerivative
      (fun y => Periodic.coordinateDerivative (fun z => PhysicalLimitVelocity.velocity g t z i) j y) j x := by
  classical
  let ν := Monster.viscosity a
  let v := GalerkinCoefficientLimit.coeff g t
  let χ := fun k : Mode d => UnitAddTorus.mFourier k x
  let Z := fun k : Mode d => χ k * transport v k i
  let P := fun k : Mode d => χ k * (derivativeSymbol i k * pressureCoeff (transport v) k)
  let F := fun k : Mode d => χ k * rhs ν v k i
  let D := fun (j : Fin d) (k : Mode d) => χ k * (derivativeSymbol j k * (derivativeSymbol j k * v k i))
  have sv (m : ℕ) : Summable (fun k => LatticeMoments.wienerWeight m k * ‖v k i‖) :=
    FourierRapid.rapid_summable (FourierRapid.rapid_limit a ha g) m ht i
  have sc (b : Mode d → ℂ) (h : Summable (fun k => ‖b k‖)) :
      Summable (fun k => χ k * b k) :=
    Summable.of_norm_bounded h (fun k => (PhysicalLimitVelocity.term_norm b k x).le)
  have sZ : Summable Z := by
    apply sc
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using transport_moments a ha g ht 0 i
  have sP : Summable P := by
    apply sc
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using
      PhysicalFourierSynthesis.derivative_moments _ (slice_moments a ha g ht) i 0
  have sD (j : Fin d) : Summable (D j) := by
    apply sc
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using
      PhysicalFourierSynthesis.derivative_moments _ (PhysicalFourierSynthesis.derivative_moments _ sv j) j 0
  have hco := (GalerkinCoefficientLimit.physical_limit_of_large a ha
    (Monster.viscosity_pos a).le (Monster.threshold_le_viscosity a) g ht).1
  have hsol : FiniteDynamics.Solenoidal v := (GalerkinCoefficientLimit.coeff_constraints g ht hco).2
  have hpoint (k : Mode d) : F k + Z k + P k = (ν : ℂ) * ∑ j : Fin d, D j k := by
    have he := (mode_balance ν v hsol k i).trans (laplacian_symbol ν v k i)
    calc
      _ = χ k * (rhs ν v k i + transport v k i + derivativeSymbol i k * pressureCoeff (transport v) k) := by
        dsimp only [F, Z, P]
        ring
      _ = χ k * ((ν : ℂ) * ∑ j : Fin d, derivativeSymbol j k * (derivativeSymbol j k * v k i)) := by rw [he]
      _ = _ := by rw [mul_left_comm, Finset.mul_sum]
  have sV : Summable (fun k => (ν : ℂ) * ∑ j : Fin d, D j k) :=
    (summable_sum (s := Finset.univ) (fun j _ => sD j)).mul_left (ν : ℂ)
  have sF : Summable F := ((sV.sub sP).sub sZ).congr (fun k => by
    change (ν : ℂ) * (∑ j : Fin d, D j k) - P k - Z k = F k
    linear_combination -(hpoint k))
  have hspec : (∑' k, F k) + (∑' k, Z k) + (∑' k, P k) =
      (ν : ℂ) * ∑ j : Fin d, ∑' k, D j k := by
    rw [← sF.tsum_add sZ, ← (sF.add sZ).tsum_add sP,
      ← Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => sD j), ← tsum_mul_left]
    exact tsum_congr hpoint
  have hD (j : Fin d) : Periodic.coordinateDerivative
      (fun y => Periodic.coordinateDerivative (fun z => PhysicalLimitVelocity.velocity g t z i) j y) j x =
      (∑' k, D j k).re :=
    PhysicalFourierSynthesis.coordinateDerivative_two_scalar (fun k => v k i) sv j j x
  rw [gradient_component a ha g ht i x]
  simp only [hD]
  change (∑' k, F k).re + (∑' k, Z k).re + (∑' k, P k).re =
    ν * ∑ j : Fin d, (∑' k, D j k).re
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum] using congrArg Complex.re hspec

end
end ModifiedNSE.PhysicalPressure
