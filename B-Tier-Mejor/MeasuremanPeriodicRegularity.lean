import MeasuremanPeriodicEvolution
import ModifiedNSE.JointFourierSynthesis
import ModifiedNSE.PhysicalClassicalLimit

open Set MeasureTheory ModifiedNSE ModifiedNSE.Wiener
open ModifiedNSE.GalerkinCoefficientLimit (coeff)
open ModifiedNSE.FourierRapid (RapidOn rapid_summable rapid_bilinear)
open ModifiedNSE.FourierTimeJets ModifiedNSE.SpacetimeDirectional ModifiedNSE.JointFourierSynthesis
open ModifiedNSE.PhysicalFourierSynthesis (scalar derivativeSymbol)
open ModifiedNSE.FourierEvolutionLimit (rhs transport)
open ModifiedNSE.PhysicalLimitVelocity (velocity)
open ModifiedNSE.PhysicalPressure (pressure pressureCoeff)
open scoped ContDiff

namespace Measureman

variable {d : ℕ} {a : Physical.Field d} {ν : ℝ}

private theorem periodic_rapid (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (g : PeriodicGalerkinTower ν (Physical.coeff a)) :
    RapidOn (coeff g) := by
  intro m
  obtain ⟨B,hB,H⟩ := periodic_limit_all_orders ha hν hs m
  refine ⟨B,hB,fun t ht k i => ?_⟩
  obtain ⟨hS,hbound⟩ := H g t ht
  have h := hS.sum_le_tsum {k} (fun p _ => mul_nonneg (LatticeMoments.weight_nonneg m p) (mass_nonneg _ p))
  rw [Finset.sum_singleton] at h
  exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => norm_nonneg (coeff g t k j))
    (Finset.mem_univ i)) (LatticeMoments.weight_nonneg _ _)).trans (h.trans hbound)

private theorem periodic_time_jets (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (n : ℕ) : SmoothTo n (coeff g) := by
  induction n with
  | zero => exact ⟨periodic_rapid ha hν hs g,periodic_limit_continuous ha hν hs g⟩
  | succ n ih => exact ⟨periodic_rapid ha hν hs g,_,FourierJetEvolution.rhs_smoothTo ν n ih,
      periodic_fourier_evolution ha hν hs g⟩

private theorem periodic_velocity_smooth (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hj : ∀ n, SmoothTo n (coeff g)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d =>
      PhysicalLimitVelocity.velocity g z.1 (Periodic.quotientPoint z.2)) (forward d) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  have h := synthesis_smooth (hj) i
    (fun _ => (1 : ℂ)) 0 1 zero_le_one (fun k => by simp [LatticeMoments.wienerWeight])
  have hreal := Complex.reCLM.contDiff.comp_contDiffOn h
  apply hreal.congr
  intro z _
  change (PhysicalFourierSynthesis.scalar (fun k => GalerkinCoefficientLimit.coeff g z.1 k i)
    (Periodic.quotientPoint z.2)).re = (synthesis (GalerkinCoefficientLimit.coeff g) i
      (fun _ => (1 : ℂ)) z).re
  simp only [synthesis, one_mul]

/-- The pressure is the real part of a finite sum of order-zero multipliers
of the full transport. This proof includes the empty coordinate sum. -/
private theorem periodic_pressure_smooth (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hj : ∀ n, SmoothTo n (coeff g)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d =>
      PhysicalPressure.pressure g z.1 (Periodic.quotientPoint z.2)) (forward d) := by
  let v := GalerkinCoefficientLimit.coeff g
  let tr : ℝ → Coeff d := fun t => FourierEvolutionLimit.transport (v t)
  have hc (n : ℕ) : SmoothTo n tr := smoothTo_bilinear n
    (hj n) (hj n)
  let C : ℂ := Complex.I / ((2 * Real.pi : ℝ) : ℂ)
  let r (j : Fin d) (k : Mode d) : ℂ := C * ((k j : ℂ) / (latticeSq k : ℂ))
  have hbound (j : Fin d) (k : Mode d) : ‖r j k‖ ≤ ‖C‖ * LatticeMoments.wienerWeight 0 k := by
    change ‖C * ((k j : ℂ) / (latticeSq k : ℂ))‖ ≤ _
    rw [norm_mul]
    simpa only [LatticeMoments.wienerWeight, pow_zero] using
      mul_le_mul_of_nonneg_left (PhysicalPressure.ratio_bound k j) (norm_nonneg C)
  have hsum : ContDiffOn ℝ ∞ (fun z => ∑ j : Fin d, synthesis tr j (r j) z) (forward d) :=
    ContDiffOn.sum (fun j _ => synthesis_smooth hc j (r j) 0 ‖C‖ (norm_nonneg _) (hbound j))
  apply (Complex.reCLM.contDiff.comp_contDiffOn hsum).congr
  intro z hz
  change (PhysicalFourierSynthesis.scalar (PhysicalPressure.pressureCoeff (tr z.1))
    (Periodic.quotientPoint z.2)).re = (∑ j : Fin d, synthesis tr j (r j) z).re
  apply congrArg Complex.re
  let χ (k : Mode d) := UnitAddTorus.mFourier k (Periodic.quotientPoint z.2)
  have hchar (k : Mode d) : ‖χ k‖ = 1 := by
    change ‖UnitAddTorus.mFourier k (Periodic.quotientPoint z.2)‖ = 1
    rw [← PhysicalFourierSynthesis.character_eq_torus]
    exact PhysicalFourierSynthesis.fourierCharacter_norm k z.2
  have hterm (j : Fin d) : Summable (fun k => χ k * (r j k * tr z.1 k j)) := by
    have hj := FourierRapid.rapid_summable (smoothTo_rapid (hc 0)) 0 hz.1 j
    apply Summable.of_norm_bounded (hj.mul_left ‖C‖)
    intro k
    rw [norm_mul, hchar, one_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound j k) (norm_nonneg _)
  calc
    _ = ∑' k : Mode d, ∑ j : Fin d, χ k * (r j k * tr z.1 k j) := by
      unfold PhysicalFourierSynthesis.scalar
      apply tsum_congr
      intro k
      change χ k * (C * ∑ j : Fin d, ((k j : ℂ) / (latticeSq k : ℂ)) * tr z.1 k j) = _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [r]
      ring
    _ = _ := Summable.tsum_finsetSum (fun j _ => hterm j)


private theorem pressure_moments (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (hr : RapidOn (coeff g)) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    Summable (fun k => LatticeMoments.wienerWeight m k * ‖pressureCoeff (transport (coeff g t)) k‖) :=
  PhysicalPressure.pressureCoeff_moments _ m (rapid_summable (rapid_bilinear hr hr) m ht)

private theorem pressure_mean (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hr : RapidOn (coeff g))
    {t : ℝ} (ht : 0 ≤ t) : (∫ x, pressure g t x) = 0 := by
  let b := pressureCoeff (transport (GalerkinCoefficientLimit.coeff g t))
  have hb : Summable (fun k => ‖b k‖) := by
    simpa only [b, LatticeMoments.wienerWeight, pow_zero, one_mul] using pressure_moments g hr ht 0
  have hint := (PhysicalLimitVelocity.scalar_continuous hb).integrable_of_hasCompactSupport
    (μ := (volume : Measure (Periodic.Torus d))) (HasCompactSupport.of_compactSpace _)
  calc
    _ = (∫ x : Periodic.Torus d, scalar b x).re := Complex.reCLM.integral_comp_comm hint
    _ = 0 := by rw [PhysicalLimitVelocity.scalar_mean_zero hb (PhysicalPressure.pressureCoeff_zero _), Complex.zero_re]

private theorem pressure_gradient (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hr : RapidOn (coeff g))
    {t : ℝ} (ht : 0 ≤ t) (j : Fin d) (x : Periodic.Torus d) :
    Periodic.coordinateDerivative (pressure g t) j x =
      (scalar (fun k => derivativeSymbol j k * pressureCoeff
        (transport (GalerkinCoefficientLimit.coeff g t)) k) x).re :=
  PhysicalFourierSynthesis.coordinateDerivative_scalar _ (pressure_moments g hr ht) j x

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

private theorem pressure_balance (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (hr : RapidOn (coeff g)) {t : ℝ} (ht : 0 ≤ t) (hsol : FiniteDynamics.Solenoidal (coeff g t)) (i : Fin d) (x : Periodic.Torus d) :
    (scalar (fun k => rhs ν (GalerkinCoefficientLimit.coeff g t) k i) x).re +
      (scalar (fun k => transport (GalerkinCoefficientLimit.coeff g t) k i) x).re +
      Periodic.coordinateDerivative (pressure g t) i x =
    ν * ∑ j : Fin d, Periodic.coordinateDerivative
      (fun y => Periodic.coordinateDerivative (fun z => PhysicalLimitVelocity.velocity g t z i) j y) j x := by
  classical
  let v := GalerkinCoefficientLimit.coeff g t
  let χ := fun k : Mode d => UnitAddTorus.mFourier k x
  let Z := fun k : Mode d => χ k * transport v k i
  let P := fun k : Mode d => χ k * (derivativeSymbol i k * pressureCoeff (transport v) k)
  let F := fun k : Mode d => χ k * rhs ν v k i
  let D := fun (j : Fin d) (k : Mode d) => χ k * (derivativeSymbol j k * (derivativeSymbol j k * v k i))
  have sv (m : ℕ) : Summable (fun k => LatticeMoments.wienerWeight m k * ‖v k i‖) :=
    FourierRapid.rapid_summable hr m ht i
  have sc (b : Mode d → ℂ) (h : Summable (fun k => ‖b k‖)) :
      Summable (fun k => χ k * b k) :=
    Summable.of_norm_bounded h (fun k => (PhysicalLimitVelocity.term_norm b k x).le)
  have sZ : Summable Z := by
    apply sc
    have htr : Summable (fun k => LatticeMoments.wienerWeight 0 k * ‖transport v k i‖) :=
      rapid_summable (rapid_bilinear hr hr) 0 ht i
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using htr
  have sP : Summable P := by
    apply sc
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using
      PhysicalFourierSynthesis.derivative_moments _ (pressure_moments g hr ht) i 0
  have sD (j : Fin d) : Summable (D j) := by
    apply sc
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using
      PhysicalFourierSynthesis.derivative_moments _ (PhysicalFourierSynthesis.derivative_moments _ sv j) j 0
  have hpoint (k : Mode d) : F k + Z k + P k = (ν : ℂ) * ∑ j : Fin d, D j k := by
    have he := (PhysicalPressure.mode_balance ν v hsol k i).trans (laplacian_symbol ν v k i)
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
  rw [pressure_gradient g hr ht i x]
  simp only [hD]
  change (∑' k, F k).re + (∑' k, Z k).re + (∑' k, P k).re =
    ν * ∑ j : Fin d, (∑' k, D j k).re
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum] using congrArg Complex.re hspec

/-- The small inverse angular-frequency mass condition yields a single global
ordinary smooth velocity and normalized pressure at the prescribed viscosity,
on every finite-dimensional unit torus. -/
theorem periodic_regular_of_small_inverse_mass (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) : Periodic.Regular ν a := by
  obtain ⟨_,g,_⟩ := periodic_mem_fourierClass ha hν hs
  have hj := periodic_time_jets ha hν hs g
  have hr := periodic_rapid ha hν hs g
  refine ⟨velocity g, pressure g, fun T _ => ?_⟩
  have hw : Ico (0 : ℝ) T ×ˢ (univ : Set (Periodic.Space d)) ⊆ forward d :=
    fun _ hz => ⟨hz.1.1,hz.2⟩
  have constraints (t : ℝ) (ht : 0 ≤ t) :=
    GalerkinCoefficientLimit.coeff_constraints g ht (periodic_coeff_tendsto ha hν hs g ht)
  refine ⟨PhysicalLimitVelocity.initial a ha g,(periodic_velocity_smooth g hj).mono hw,
    (periodic_pressure_smooth g hj).mono hw,?_,?_,?_,?_⟩
  · intro t ht x i
    have hc := constraints t ht.1
    have hder := PhysicalFourierSynthesis.scalar_time_derivative hr
      (smoothTo_rapid (FourierJetEvolution.rhs_smoothTo ν 0 (hj 0)))
      (periodic_fourier_evolution ha hν hs g) x i t ht.1
    have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hder).derivWithin (uniqueDiffOn_Ici _ _ ht.1)
    have hconv := PhysicalLimitTransport.convection_eq_transport (coeff g t)
      (fun j m => rapid_summable hr m ht.1 j) hc.1 i x
    change derivWithin (fun s => velocity g s x i) (Ici 0) t + _ + _ = _
    rw [show derivWithin (fun s => velocity g s x i) (Ici 0) t =
      (scalar (fun k => rhs ν (coeff g t) k i) x).re from hd]
    change _ + (∑ j, velocity g t x j * Periodic.coordinateDerivative (fun y => velocity g t y i) j x) + _ = _
    rw [show (∑ j, velocity g t x j * Periodic.coordinateDerivative (fun y => velocity g t y i) j x) =
      (scalar (fun k => transport (coeff g t) k i) x).re from hconv]
    exact pressure_balance g hr ht.1 hc.2 i x
  · intro t ht x
    exact PhysicalFourierSynthesis.divergence_field (coeff g t)
      (fun i m => rapid_summable hr m ht.1 i) (constraints t ht.1).2 x
  · intro t ht
    apply PhysicalLimitVelocity.synthesis_mean_zero (coeff g t) _ (GalerkinCoefficientLimit.coeff_zero_mode g ht.1)
    intro i
    simpa only [LatticeMoments.wienerWeight,pow_zero,one_mul] using rapid_summable hr 0 ht.1 i
  · exact fun t ht => pressure_mean g hr ht.1

end Measureman

#print axioms Measureman.periodic_regular_of_small_inverse_mass
