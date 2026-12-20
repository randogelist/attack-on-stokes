import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CX_PNT_Q_FOURTH.main

/-! The finite Riesz readout and its conditional principal consequences. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter MeasureTheory OverflowResidueRH
open Secondgen.Admission.OddURH
open Secondgen.Admission.OddURH.PrincipalFourth

variable {d : ℕ}

/-- A complex weight at each prime, measured at order zero. -/
def scale (p : Fin d → Nat.Primes) (f : Fin d → ℂ) (i : Fin d) : ℂ :=
  ((p i).val : ℂ)^3 * f i

def weighted (p : Fin d → Nat.Primes) (f : Fin d → ℂ) : ℂ :=
  ∑ i, (Real.log ((p i).val : ℝ) : ℂ) * f i

theorem measured (p : Fin d → Nat.Primes) (f : Fin d → ℂ) :
    readout (primeHeat p (scale p f)) 0 = weighted p f := by
  rw [(PRIME_HEAT_LAGUERRE_PAIRING p (scale p f) 0).2.1, primeMoment_expand,
    weighted]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((p i).val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p i).property.ne_zero
  have hc := pow_ne_zero 3 h
  simp only [momentTerm, pow_zero, mul_one, scale, weight, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [div_eq_mul_inv]
  calc
    _ = ((p i).val : ℂ)^3 * (((p i).val : ℂ)^3)⁻¹ *
        ((Real.log ((p i).val : ℝ) : ℂ) * f i) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hc, one_mul]

theorem measured_energy (p : Fin d → Nat.Primes) (f : Fin d → ℂ) :
    ‖weighted p f‖^2 ≤
      4 * ∫ t : ℝ in Set.Ioi 0, ‖primeHeat p (scale p f) t‖^2 / t := by
  have he := (heat_energy p (scale p f)).2
  have hm := (PRIME_HEAT_LAGUERRE_PAIRING p (scale p f) 0).2.1.symm.trans
    (measured p f)
  have h := sum_le_hasSum ({0} : Finset ℕ)
    (fun n _ => div_nonneg (sq_nonneg _) (denom_pos n).le) he
  simpa [hm, denom] using h

/-- On known distinct support use only the first d observed inputs. -/
def transfer (p : Fin d → Nat.Primes) (u : ℝ → ℂ) (f : Fin d → ℂ) : ℂ :=
  readout (primeHeat p (scale p (fun i => f i *
    (1 / (weight (p i) : ℂ) * ∑ n : Fin d,
      lagrangeCoeff (node ∘ p) i n * readout u n.val)))) 0

theorem transfer_exact (p : Fin d → Nat.Primes) (hp : Function.Injective p)
    (c f : Fin d → ℂ) :
    transfer p (primeHeat p c) f = weighted p (f * c) := by
  rw [transfer, measured]
  refine congrArg (weighted p) ?_
  funext i
  rw [Pi.mul_apply, ← recover_heat hp c i]

/-- At composite sites the placeholder is 2 and its coefficient is zero.
The recovery statement above is never applied to this padded list. -/
def support (N : ℕ) (i : Fin N) : Nat.Primes :=
  if h : i.val.Prime then ⟨i.val, h⟩ else ⟨2, Nat.prime_two⟩

def weights (N : ℕ) (i : Fin N) : ℂ :=
  if i.val.Prime then ((1 - (i.val : ℝ) / (N : ℝ) : ℝ) : ℂ) else 0

def heatMean (N : ℕ) : ℝ :=
  (readout (primeHeat (support N) (scale (support N) (weights N))) 0).re

/-- Exact cutoff equality including N = 0. -/
theorem heat_riesz (N : ℕ) :
    heatMean N = SplitPNT.riesz primeWeight N := by
  have h : weighted (support N) (weights N) =
      (SplitPNT.riesz primeWeight N : ℂ) := by
    rw [weighted, SplitPNT.riesz, ← Fin.sum_univ_eq_sum_range
      (fun n : ℕ => (1 - (n : ℝ) / (N : ℝ)) * primeWeight n), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hp : i.val.Prime
    · simp [weights, support, primeWeight, hp, mul_comm]
    · simp [weights, primeWeight, hp]
  rw [heatMean, measured, h, Complex.ofReal_re]

theorem heat_product (N : ℕ) :
    heatMean N = Real.log (primeProduct N : ℝ) / (N : ℝ) :=
  (heat_riesz N).trans (log_product_riesz N).symm

/-- The measured estimate at one exponent. -/
def HeatAt (a : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop,
    ((m^4 : ℕ) : ℝ) / 2 - B * ((m^4 : ℕ) : ℝ)^a ≤ heatMean (m^4)

def HeatFourth : Prop := ∀ a : ℝ, 1/2 < a → a < 1 → HeatAt a

theorem heatAt_iff (a : ℝ) : HeatAt a ↔ FourthPrimeAt a := by
  simp only [HeatAt, FourthPrimeAt, heat_riesz]

theorem heatFourth_iff : HeatFourth ↔ CX_PNT_Q_FOURTH := by
  simp only [HeatFourth, HeatAt, CX_PNT_Q_FOURTH, heat_product]

/-- The one-exponent receiver suffices for a smaller disk. -/
theorem xi_nonzero_of_heatAt {a : ℝ} (ha : 1/2 < a) (ha1 : a < 1)
    (h : HeatAt a) {s : ℂ} (hs : a < s.re) :
    entireRiemannXi s ≠ 0 :=
  xi_nonzero ha ha1 ((heatAt_iff a).mp h) hs

theorem disk_of_heatAt {a : ℝ} (ha : 1/2 < a) (ha1 : a < 1)
    (h : HeatAt a) (t : ℝ) (w : ℂ) (hw : ‖w‖ < 2-a) :
    entireRiemannXi (2 + (t : ℂ) * Complex.I + w) ≠ 0 := by
  apply xi_nonzero_of_heatAt ha ha1 h
  have hlow : -‖w‖ ≤ w.re := (abs_le.mp (Complex.abs_re_le_norm w)).1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  norm_num <;> linarith only [hw, hlow]

/-- The full open disk used at each principal Taylor center. -/
theorem principal_disk (h : HeatFourth) (t : ℝ) (w : ℂ) (hw : ‖w‖ < 3/2) :
    entireRiemannXi (2 + (t : ℂ) * Complex.I + w) ≠ 0 := by
  have hmin : (1:ℝ)/2 < min 1 (2 - ‖w‖) := lt_min (by norm_num) (by linarith)
  obtain ⟨a, ha, ha'⟩ := exists_between hmin
  obtain ⟨ha1, haw⟩ := lt_min_iff.mp ha'
  exact disk_of_heatAt ha ha1 (h a ha ha1) t w (by linarith only [haw])

theorem rh_of_heatFourth (h : HeatFourth) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_CX_PNT_Q_FOURTH (heatFourth_iff.mp h)

theorem right_of_heatFourth (h : HeatFourth) {s : ℂ} (hs : 1/2 < s.re) :
    entireRiemannXi s ≠ 0 := by
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hs (by norm_num : (1:ℝ)/2 < 1))
  have h1 := (lt_min_iff.mp ha').2
  exact xi_nonzero_of_heatAt ha h1 (h a ha h1) (lt_min_iff.mp ha').1

end PrimeRadialHeatIsometry.PrincipalBridge

end
