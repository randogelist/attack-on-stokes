import AttackOnYM.NSEObstruction
import MethbokeAddon.WeakFouriermanB.FiniteCapAdmission
import ModifiedNSE.CofinalEnergy
import ModifiedNSE.CofinalLimit
import SingularClosure.CubicBudget

/-! Discharge B01 using the native cubic energy estimate and cofinal
Galerkin compactness. The fixed horizon is QFB cutoff + 1 in fixed time
units, not necessarily the maximal lifetime. Prepared, uncompiled source. -/
set_option autoImplicit false
open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.WeakFouriermanB
open scoped Interval Topology

namespace AttackOnYM
noncomputable section

theorem canonicalY_eq_coefficientDissipation (d : ObstructedDatum)
    (n : ℕ) (t : ℝ) :
    canonicalY d n t =
      coefficientDissipation (n + 1)
        ((MethbokeAddon.EhrenfestObstruction.canonicalFamily
          d.viscosity d.viscosity_pos d.datum n).coeff t) := by
  unfold canonicalY MethbokeAddon.EhrenfestObstruction.canonicalEnstrophy
    MethbokeAddon.EhrenfestObstruction.halfEnstrophy
  ring

theorem canonicalAction_peak_bound (d : ObstructedDatum) (n : ℕ)
    (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hbudget : canonicalAction d T n ≤ R) :
    ∀ t ∈ Icc (0 : ℝ) T,
      coefficientDissipation (n + 1)
        ((MethbokeAddon.EhrenfestObstruction.canonicalFamily
          d.viscosity d.viscosity_pos d.datum n).coeff t) ≤
      physicalDissipation d.datum.val *
        Real.exp ((galerkinEnstrophyConstant / d.viscosity ^ 3) * R) := by
  let g := MethbokeAddon.EhrenfestObstruction.canonicalFamily
    d.viscosity d.viscosity_pos d.datum n
  let y : ℝ → ℝ := fun t => coefficientDissipation (n + 1) (g.coeff t)
  let z : ℝ → ℝ := fun t => Real.sqrt (coefficientLaplacianSquare (n + 1) (g.coeff t))
  let rate : ℝ → ℝ := fun t => coefficientEnstrophyRate d.viscosity (n + 1) (g.coeff t)
  let κ : ℝ := galerkinEnstrophyConstant / d.viscosity ^ 3
  have hκ : 0 ≤ κ :=
    div_nonneg galerkinEnstrophyConstant_pos.le (pow_nonneg d.viscosity_pos.le _)
  have hy : ContinuousOn y (Icc 0 T) :=
    g.coefficientDissipation_continuousOn.mono (fun t ht => ht.1)
  have hz : ContinuousOn z (Icc 0 T) :=
    (Real.continuous_sqrt.comp_continuousOn
      g.coefficientLaplacianSquare_continuousOn).mono (fun t ht => ht.1)
  have hd : ContinuousOn rate (Icc 0 T) :=
    g.coefficientEnstrophyRate_continuousOn.mono (fun t ht => ht.1)
  have hy0 : y 0 ≤ physicalDissipation d.datum.val :=
    g.coefficientDissipation_initial_le d.datum.property
  have hyn : ∀ t ∈ Icc 0 T, 0 ≤ y t :=
    fun t _ => coefficientDissipation_nonneg (n + 1) (g.coeff t)
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt y (rate t) t :=
    fun t ht => (g.coefficientDissipation_hasDerivWithinAt ht.1.le).hasDerivAt
      (Ici_mem_nhds ht.1)
  have hcubic : ∀ t ∈ Ioo 0 T, rate t + d.viscosity * (z t)^2 ≤ κ * (y t)^3 := by
    intro t ht
    dsimp only [z]
    rw [Real.sq_sqrt (coefficientLaplacianSquare_nonneg (n + 1) (g.coeff t))]
    exact galerkin_local_cubic_inequality d.viscosity d.viscosity_pos
      d.datum.val (n + 1) g t ht.1.le
  have hb : (∫ t in (0 : ℝ)..T, (y t)^2) ≤ R := by
    simpa only [canonicalAction, canonicalY_eq_coefficientDissipation, y, g] using hbudget
  have hacc := CUBIC_ENERGY_OF_SQUARE_BUDGET
    (ν := d.viscosity) (κ := κ) (T := T) (M := R)
    (y₀ := physicalDissipation d.datum.val)
    d.viscosity_pos hκ hT hR hy hz hd hyn hy0 hderiv hcubic hb
  intro t ht
  have hZ : 0 ≤ ∫ s in (0 : ℝ)..t, (z s)^2 :=
    intervalIntegral.integral_nonneg_of_forall ht.1 (fun s => sq_nonneg (z s))
  exact (le_add_of_nonneg_right (mul_nonneg d.viscosity_pos.le hZ)).trans (hacc t ht)

/-- If a bounded cofinal action subsequence existed, it would provide an
actual smooth cap beyond the QFB cutoff, hence a global smooth solution.
This proof does not import the obstruction axiom. -/
theorem NSE_FOURIERMAN_DIVERGENCE_NATIVE :
    NSE_FOURIERMAN_DIVERGENCE_PROVIDER := by
  classical
  intro d
  let H := QuasiFeffermanB.cutoff (criticalL2Representative d.datum.val) d.viscosity
  let T := H + 1
  have hH : 0 ≤ H :=
    QuasiFeffermanB.CUTOFF_NONNEG (criticalL2Representative d.datum.val) d.viscosity_pos
  have hHT : H < T := by dsimp [T]; linarith
  have hT : 0 < T := hH.trans_lt hHT
  refine ⟨⟨T, hT, ?_⟩⟩
  intro R
  by_contra hno
  have hfreq : ∃ᶠ n : ℕ in atTop, canonicalAction d T n ≤ max R 0 := by
    apply frequently_atTop.mpr
    intro N
    by_contra hnone
    apply hno
    refine ⟨N, ?_⟩
    intro n hn
    exact lt_of_not_ge (fun hb => hnone ⟨n, hn, hb.trans (le_max_left R 0)⟩)
  obtain ⟨φ, hφ, hbounded⟩ := extraction_of_frequently_atTop hfreq
  let K := physicalDissipation d.datum.val *
    Real.exp ((galerkinEnstrophyConstant / d.viscosity ^ 3) * max R 0)
  have hK : 0 ≤ K := mul_nonneg
    (integral_nonneg (gradientSquareDensity_nonneg d.datum.val))
    (Real.exp_pos _).le
  let g : ∀ n : ℕ, GalerkinSolution d.viscosity d.datum.val (φ n + 1) :=
    fun n => MethbokeAddon.EhrenfestObstruction.canonicalFamily
      d.viscosity d.viscosity_pos d.datum (φ n)
  have hcap : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      coefficientDissipation (φ n + 1) ((g n).coeff t) ≤ K := by
    intro n t ht
    exact canonicalAction_peak_bound d (φ n) T (max R 0) hT.le
      (le_max_right R 0) (hbounded n) t ht
  obtain ⟨U, hTU, S, hS, hH2⟩ :=
    ModifiedNSE.CofinalEnergy.h2_past_window d.viscosity_pos φ g hT.le hK hcap
  have hU : 0 < U := hT.trans hTU
  obtain ⟨L, hL⟩ := ModifiedNSE.Cofinal.local_sobolev_flow_of_cofinal_H2
    d.viscosity d.viscosity_pos d.datum.val d.datum.property
    φ hφ U hU S hS hH2
  obtain ⟨v, p, hglobal, _⟩ := finite_cap_classical_admission
    d.viscosity U d.datum.val L.velocity L.pressure
    d.viscosity_pos (hHT.trans hTU)
    (L.initialClassicalFront hU d.datum.val d.datum.property hL)
  exact d.no_global ⟨v, p, hglobal⟩

end
end AttackOnYM
