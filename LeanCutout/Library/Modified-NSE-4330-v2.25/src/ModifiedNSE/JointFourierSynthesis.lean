import ModifiedNSE.SpacetimeDirectional
import ModifiedNSE.FourierJetEvolution
import ModifiedNSE.PhysicalPressure

/-! Joint smoothness of the reconstructed velocity and pressure on closed forward spacetime. -/

set_option autoImplicit false

namespace ModifiedNSE.JointFourierSynthesis
noncomputable section
open Set FourierTimeJets SpacetimeDirectional
open scoped ContDiff BigOperators
variable {d : ℕ}

/-- A chain of forward time derivatives with rapid Fourier decay permits
termwise joint differentiation to every prescribed finite order. -/
theorem synthesis_contDiffOn_nat (n : ℕ) :
    ∀ (c : ℝ → Coeff d), SmoothTo (n + 1) c → ∀ (i : Fin d)
      (r : Mode d → ℂ) (m : ℕ) (A : ℝ), 0 ≤ A →
      (∀ k, ‖r k‖ ≤ A * LatticeMoments.wienerWeight m k) →
      ContDiffOn ℝ n (synthesis c i r) (forward d) := by
  induction n with
  | zero =>
    intro c hc i r m A hA hr
    obtain ⟨hc, c', hc', hd⟩ := hc
    exact contDiffOn_zero.mpr
      (directional c c' hc (smoothTo_rapid hc') hd i r m A hA hr).1.continuousOn
  | succ n ih =>
    intro c h i r m A hA hr
    have hlow := smoothTo_down (n + 1) h
    obtain ⟨hc, c', hc', hd⟩ := h
    obtain ⟨hdiff, hformula⟩ := directional c c' hc (smoothTo_rapid hc') hd i r m A hA hr
    change ContDiffOn ℝ ((n : ℕ∞ω) + 1) (synthesis c i r) (forward d)
    apply contDiffOn_succ_of_fderiv_apply hdiff (by simp)
    intro y
    obtain ⟨B, hB, hmult⟩ := directional_multiplier r m A hA hr y.2
    have ht : ContDiffOn ℝ n (fun z => (y.1 : ℂ) * synthesis c' i r z) (forward d) :=
      contDiffOn_const.mul (ih c' hc' i r m A hA hr)
    have hs := ih c hlow i (fun k => PhysicalFourierSynthesis.phase k y.2 * r k)
      (m + 1) B hB hmult
    exact (ht.add hs).congr (fun z hz => hformula z hz y)

theorem synthesis_smooth {c : ℝ → Coeff d} (hc : ∀ n, SmoothTo n c)
    (i : Fin d) (r : Mode d → ℂ) (m : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hr : ∀ k, ‖r k‖ ≤ A * LatticeMoments.wienerWeight m k) :
    ContDiffOn ℝ ∞ (synthesis c i r) (forward d) :=
  contDiffOn_infty.mpr (fun n => synthesis_contDiffOn_nat n c (hc (n+1)) i r m A hA hr)

theorem velocity_smooth (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d =>
      PhysicalLimitVelocity.velocity g z.1 (Periodic.quotientPoint z.2)) (forward d) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  have h := synthesis_smooth (FourierJetEvolution.coeff_smoothTo a ha g) i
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
theorem pressure_smooth (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d =>
      PhysicalPressure.pressure g z.1 (Periodic.quotientPoint z.2)) (forward d) := by
  let v := GalerkinCoefficientLimit.coeff g
  let tr : ℝ → Coeff d := fun t => FourierEvolutionLimit.transport (v t)
  have hc (n : ℕ) : SmoothTo n tr := smoothTo_bilinear n
    (FourierJetEvolution.coeff_smoothTo a ha g n) (FourierJetEvolution.coeff_smoothTo a ha g n)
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

end
end ModifiedNSE.JointFourierSynthesis
