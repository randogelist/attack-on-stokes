import AttackOnTPC.RHTPC.Spine.IntegratedMargin
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transfer from the integrated explicit formula to the arithmetic margin

The two analytic inputs use the same zeros with their actual orders of
vanishing. The mass input uses 1/(ρ(1-ρ)), which becomes 1/‖ρ‖² on RH.
The integrated formula has the different denominator ρ(ρ+1).
-/

set_option autoImplicit false
noncomputable section
open Filter ComplexConjugate

namespace AttackOnTPC.RHTPC

/-- Every nontrivial zero occurs once per unit of its analytic multiplicity.
The exclusions coincide with those in Mathlib's RiemannHypothesis. -/
structure ZetaZeroOccurrence where
  z : ℂ
  isZero : riemannZeta z = 0
  notTrivial : ¬ ∃ m : ℕ, z = -2 * (m + 1)
  neOne : z ≠ 1
  slot : Fin (analyticOrderNatAt riemannZeta z)

def integratedZeroTerm (n : ℕ) (ρ : ZetaZeroOccurrence) : ℂ :=
  (n : ℂ) ^ (1 + ρ.z) / (ρ.z * (ρ.z + 1))

/-- The integrated explicit formula with its linear and bounded terms
collected into a single remainder. -/
def IntegratedExplicitFormula : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
    ‖((integratedPsi n - (n : ℝ)^2 / 2 : ℝ) : ℂ) +
      ∑' ρ : ZetaZeroOccurrence, integratedZeroTerm n ρ‖ ≤ K * (n : ℝ)

/-- The classical mass 2 + γ - log(4π) is less than 1/20.
HasSum records convergence as well as the value. -/
def ZeroMassBound : Prop :=
  ∃ M : ℝ, M ≤ 1 / 20 ∧
    HasSum (fun ρ : ZetaZeroOccurrence => (ρ.z * (1 - ρ.z))⁻¹) (M : ℂ)

private theorem zero_on_line (hrh : _root_.RiemannHypothesis) (ρ : ZetaZeroOccurrence) :
    ρ.z.re = 1 / 2 :=
  hrh ρ.z ρ.isZero ρ.notTrivial ρ.neOne

private theorem mass_on_line {z : ℂ} (hz : z.re = 1 / 2) :
    (z * (1 - z))⁻¹ = (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  have he : 1 - z = conj z := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith only [hz]
    · rw [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub]
  rw [he, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_inv]

theorem zeroMass_on_RH (hrh : _root_.RiemannHypothesis) (hm : ZeroMassBound) :
    ∃ M : ℝ, M ≤ 1 / 20 ∧
      HasSum (fun ρ : ZetaZeroOccurrence => (‖ρ.z‖ ^ 2)⁻¹) M := by
  obtain ⟨M, hM, hsum⟩ := hm
  refine ⟨M, hM, Complex.hasSum_ofReal.mp ?_⟩
  have he : (fun ρ : ZetaZeroOccurrence => (ρ.z * (1 - ρ.z))⁻¹) =
      (fun ρ : ZetaZeroOccurrence => (((‖ρ.z‖ ^ 2)⁻¹ : ℝ) : ℂ)) :=
    funext fun ρ => mass_on_line (zero_on_line hrh ρ)
  rw [he] at hsum
  exact hsum

private theorem zero_denom_bound {z : ℂ} (hz : z.re = 1 / 2) :
    (‖z‖ * ‖z + 1‖)⁻¹ ≤ (‖z‖ ^ 2)⁻¹ := by
  have hp : 0 < ‖z‖ :=
    lt_of_lt_of_le (by linarith only [hz] : 0 < z.re) (Complex.re_le_norm z)
  have hnorm : ‖z‖ ≤ ‖z + 1‖ := by
    rw [Complex.norm_def z, Complex.norm_def (z + 1)]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, add_zero]
    linarith only [hz]
  apply inv_anti₀ (pow_pos hp 2)
  rw [sq]
  exact mul_le_mul_of_nonneg_left hnorm hp.le

theorem integratedZeroTerm_bound (hrh : _root_.RiemannHypothesis) {n : ℕ}
    (hn : 0 < n) (ρ : ZetaZeroOccurrence) :
    ‖integratedZeroTerm n ρ‖ ≤ (n : ℝ) * Real.sqrt n * (‖ρ.z‖ ^ 2)⁻¹ := by
  have hz := zero_on_line hrh ρ
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [integratedZeroTerm, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn,
    Complex.add_re, Complex.one_re, hz, Real.rpow_add hn', Real.rpow_one,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (zero_denom_bound hz)
    (mul_nonneg hn'.le (Real.sqrt_nonneg _))

/-- The comparison proves convergence before the norm of the sum is used. -/
theorem integratedZeroSum_bound (hrh : _root_.RiemannHypothesis) (hm : ZeroMassBound)
    {n : ℕ} (hn : 0 < n) :
    Summable (integratedZeroTerm n) ∧
      ‖∑' ρ : ZetaZeroOccurrence, integratedZeroTerm n ρ‖ ≤
        (n : ℝ) * Real.sqrt n / 20 := by
  obtain ⟨M, hM, hsum⟩ := zeroMass_on_RH hrh hm
  have hmajor := hsum.mul_left ((n : ℝ) * Real.sqrt n)
  have hterm := integratedZeroTerm_bound hrh hn
  have hs : Summable (integratedZeroTerm n) :=
    Summable.of_norm_bounded hmajor.summable hterm
  refine ⟨hs, (hs.hasSum.norm_le_of_bounded hmajor hterm).trans ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hM
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.sqrt_nonneg (n : ℝ)))
  linarith only [hmul]

theorem integratedEstimate_of_zeros (hf : IntegratedExplicitFormula) (hm : ZeroMassBound) :
    IntegratedEstimate := by
  intro hrh
  obtain ⟨K, _, hformula⟩ := hf
  obtain ⟨N, hN⟩ := exists_nat_gt ((80 * K)^2)
  filter_upwards [hformula, eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)]
    with n hrem hn hn1
  have hs := (integratedZeroSum_bound hrh hm (n := n) hn1).2
  have hscale : 80 * K ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (hN.le.trans (Nat.cast_le.mpr hn))
  have hcost := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α := ℝ) n)
  let e : ℝ := integratedPsi n - (n : ℝ)^2 / 2
  let s : ℂ := ∑' ρ : ZetaZeroOccurrence, integratedZeroTerm n ρ
  calc
    |e| = ‖(e : ℂ) + s - s‖ := by
      rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(e : ℂ) + s‖ + ‖s‖ := norm_sub_le _ _
    _ ≤ K * (n : ℝ) + (n : ℝ) * Real.sqrt n / 20 := add_le_add hrem hs
    _ ≤ (n : ℝ) * Real.sqrt n / 16 := by linarith only [hcost]

end AttackOnTPC.RHTPC
