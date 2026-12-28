import Ramanujanse.T3Liouville.WindowApprox.main
import SingularClosure.CriticalInvariant
import SingularClosure.CriticalPositiveTimeScalar
import SingularClosure.EnstrophyAbsorption
import SingularClosure.GalerkinEnergyIntegral
import SingularClosure.PeriodicPoincare

/-! Uniform eventual smallness for the canonical Galerkin family.
The energy identity supplies a small value of D. The spectral gap
then absorbs the cubic term as long as D stays below a fixed barrier. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped Interval

namespace T3Liouville.R89

/-- Apply the right-derivative invariant starting at a selected time s. -/
private theorem after_small_value {D : ℝ → ℝ} {s t a b : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hab : a < b)
    (hc : ContinuousOn D (Ici 0)) (hinit : D s ≤ a)
    (hd : ∀ r : ℝ, 0 ≤ r → ∃ v : ℝ,
      HasDerivWithinAt D v (Ici 0) r ∧ (D r ≤ b → v ≤ 0)) :
    D t ≤ a := by
  let A : ℝ → ℝ := fun r => D (r + s)
  let d := derivWithin A (Ici 0)
  have hT : 0 ≤ t - s := sub_nonneg.mpr hst
  have hmap : MapsTo (fun r : ℝ => r + s) (Ici 0) (Ici 0) :=
    fun _ hr => add_nonneg hr hs
  have hA : ContinuousOn A (Icc 0 (t - s)) :=
    (hc.comp (f := fun r : ℝ => r + s)
      (continuous_id.add continuous_const).continuousOn hmap).mono (fun _ hr => hr.1)
  have hA₀ : A 0 ≤ a := by simpa only [A, zero_add] using hinit
  have hshift : ∀ r ∈ Ico (0 : ℝ) (t - s),
      HasDerivWithinAt A (d r) (Ici 0) r ∧ (A r ≤ b → d r ≤ 0) := by
    intro r hr
    obtain ⟨v, hv, hsign⟩ := hd (r + s) (add_nonneg hr.1 hs)
    have hlin : HasDerivWithinAt (fun x : ℝ => x + s) 1 (Ici 0) r :=
      ((hasDerivAt_id' r).add_const s).hasDerivWithinAt
    have hder : HasDerivWithinAt A v (Ici 0) r := by
      simpa only [A, Function.comp_def, mul_one] using
        HasDerivWithinAt.comp (h := fun x : ℝ => x + s) r hv hlin hmap
    have he : d r = v := hder.derivWithin ((uniqueDiffOn_Ici 0) r hr.1)
    rw [he]
    exact ⟨hder, hsign⟩
  have hi := scalar_invariant_of_deriv_nonpos_below (d := d) hT hab hA hA₀
    (fun r hr => (hshift r hr).1) (fun r hr => (hshift r hr).2)
    (t - s) ⟨hT, le_rfl⟩
  simpa only [A, sub_add_cancel] using hi

private theorem absorb_below_gap {ν K y z : ℝ} (hν : 0 < ν) (hK : 0 < K)
    (hy : 0 ≤ y) (hsmall : y ≤ min 1 (ν * (4 * Real.pi ^ 2) / K))
    (hgap : 4 * Real.pi ^ 2 * y ≤ z) :
    K * y ^ 3 ≤ ν * z := by
  have hy₁ : y ≤ 1 := hsmall.trans (min_le_left _ _)
  have hsq : y ^ 2 ≤ y := by
    simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hy₁ hy
  have hK₂ : K * y ^ 2 ≤ ν * (4 * Real.pi ^ 2) := by
    rw [mul_comm K]
    exact (le_div_iff₀ hK).mp (hsq.trans (hsmall.trans (min_le_right _ _)))
  calc
    K * y ^ 3 = K * y ^ 2 * y := by ring
    _ ≤ ν * (4 * Real.pi ^ 2) * y := mul_le_mul_of_nonneg_right hK₂ hy
    _ = ν * (4 * Real.pi ^ 2 * y) := mul_assoc _ _ _
    _ ≤ ν * z := mul_le_mul_of_nonneg_left hgap hν.le

/-- The starting time depends only on the viscosity, initial dissipation
bound and requested tolerance. Neither the cutoff nor the datum enters it. -/
theorem late_bound_of_pos (ν : ℝ) (hν : 0 < ν) (R ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ (n : ℕ) (b : SmoothDatum), canonicalD ν hν b n 0 ≤ R →
      ∀ t : ℝ, T ≤ t → canonicalD ν hν b n t ≤ ε := by
  obtain ⟨C, hC, hcubic⟩ := GALERKIN_COEFFICIENT_ENSTROPHY_INEQUALITY
  let K := C / ν ^ 3
  let B := min 1 (ν * (4 * Real.pi ^ 2) / K)
  let a := min ε (B / 2)
  let M := R / (2 * ν)
  let T := |M| / a + 1
  have hK : 0 < K := div_pos hC (pow_pos hν 3)
  have hgap : 0 < 4 * Real.pi ^ 2 := mul_pos (by norm_num) (pow_pos Real.pi_pos 2)
  have hB : 0 < B := lt_min zero_lt_one (div_pos (mul_pos hν hgap) hK)
  have ha : 0 < a := lt_min hε (half_pos hB)
  have hab : a < B := (min_le_right ε (B / 2)).trans_lt (half_lt_self hB)
  have hT : 0 < T := add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg M) ha.le) one_pos
  have hmean : M / T ≤ a := by
    have ht : |M| / a < T := lt_add_one _
    apply (div_le_iff₀ hT).mpr
    rw [mul_comm a]
    exact (le_abs_self M).trans ((div_lt_iff₀ ha).mp ht).le
  refine ⟨T, hT, ?_⟩
  intro n b hinit
  let g := canonicalFamily ν hν b n
  let D := canonicalD ν hν b n
  have hD : ContinuousOn D (Ici 0) := canonicalD_continuousOn ν hν b n
  have hbudget : (∫ r in (0 : ℝ)..T, D r) ≤ M := by
    have hE : coefficientEnergy (n + 1) (g.coeff 0) ≤ R :=
      (coefficientEnergy_le_dissipation (n + 1) (g.coeff 0)).trans hinit
    have hI := GalerkinSolution.coefficientDissipation_integral_le hν g hT.le
    rw [← g.coefficientEnergy_initial_eq] at hI
    exact hI.trans (div_le_div_of_nonneg_right hE (mul_nonneg zero_le_two hν.le))
  obtain ⟨s, hs, hval⟩ := continuous_exists_point_le_integral_bound (f := D) hT
    (hD.mono (fun _ hr => hr.1)) hbudget
  have hsign : ∀ r : ℝ, 0 ≤ r → ∃ v : ℝ,
      HasDerivWithinAt D v (Ici 0) r ∧ (D r ≤ B → v ≤ 0) := by
    intro r hr
    obtain ⟨v, hv, hine⟩ := hcubic ν hν b.val (n + 1) g r hr
    refine ⟨v, hv, ?_⟩
    intro hsmall
    have hle := absorb_below_gap hν hK (canonicalD_nonneg ν hν b n r) hsmall
      (COEFFICIENT_GRADIENT_POINCARE (n + 1) (g.coeff r))
    have hsum : v + ν * coefficientLaplacianSquare (n + 1) (g.coeff r) ≤
        ν * coefficientLaplacianSquare (n + 1) (g.coeff r) := hine.trans hle
    linarith only [hsum]
  intro t ht
  exact (after_small_value hs.1 (hs.2.trans ht) hab hD (hval.trans hmean) hsign).trans
    (min_le_left ε (B / 2))

theorem late_bound (ν : ℝ) (hν : 0 < ν) (R : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ (n : ℕ) (b : SmoothDatum), canonicalD ν hν b n 0 ≤ R →
      ∀ t : ℝ, T ≤ t → canonicalD ν hν b n t ≤ 1 :=
  late_bound_of_pos ν hν R 1 zero_lt_one

end T3Liouville.R89
end
