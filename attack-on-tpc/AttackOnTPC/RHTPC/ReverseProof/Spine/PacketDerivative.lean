import AttackOnTPC.RHTPC.ReverseProof.Spine.MellinGerm
import AttackOnTPC.RHTPC.ReverseProof.Spine.PacketSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Taylor expansion of the differentiated rank series

A factor s-z acts on the coefficients by one backward shift. Apply this
twice and differentiate the resulting germ. Evaluation of the Fréchet
derivative at one gives precisely the scalar normalized row.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

def rankJ (s : ℂ) : ℂ := s * (s+1) * rankM s

private def linearCoeff (s : ℂ) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => s * u 0
  | n+1 => s * u (n+1) - u n

private theorem linearCoeff_sum (s : ℂ) {u : ℕ → ℂ} {z y : ℂ}
    (h : HasSum (fun n : ℕ => z^n * u n) y) :
    HasSum (fun n : ℕ => z^n * linearCoeff s u n) ((s-z)*y) := by
  have ht := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one, pow_zero, one_mul] at ht
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, one_mul,
    show linearCoeff s u 0 = s*u 0 from rfl,
    show (s-z)*y - s*u 0 = s*(y-u 0) - z*y by ring]
  refine ((ht.mul_left s).sub (h.mul_left z)).congr_fun ?_
  intro n
  rw [show linearCoeff s u (n+1) = s*u (n+1) - u n from rfl, pow_succ]
  ring

private theorem derivative_coeff_germ {F : ℂ → ℂ} {u : ℕ → ℂ}
    (h : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z^n * u n) (F z)) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z^n * (((n:ℂ)+1) * u (n+1))) (deriv F z) := by
  have hp : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ u) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add] using h
  obtain ⟨r,hb⟩ := hp
  filter_upwards [hasFPowerSeriesAt_iff.mp hb.fderiv.hasFPowerSeriesAt] with z hz
  have hs := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).hasSum hz
  change HasSum (fun n : ℕ =>
    z^n • ((FormalMultilinearSeries.ofScalars ℂ u).derivSeries.coeff n 1))
    (deriv F (0+z)) at hs
  simpa only [zero_add, FormalMultilinearSeries.derivSeries_coeff_one,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] using hs

private theorem derivative_row_eq (s : ℂ) (u : ℕ → ℂ) (n : ℕ) :
    ((n:ℂ)+1) * linearCoeff s (linearCoeff (s+1) u) (n+1) =
      derivativeRow s 1 u n := by
  cases n with
  | zero =>
    simp only [linearCoeff, derivativeRow, Complex.ofReal_one, Nat.cast_zero]
    ring
  | succ k =>
    simp only [linearCoeff, derivativeRow, poleRow, linStep, Nat.cast_succ, Complex.ofReal_one,
      Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    ring

theorem packetGerms_rankJ : PacketGerms (deriv rankJ) := by
  intro t ht τ
  let s := verticalCenter t τ
  let u := rescaledCoeff (1 / mellinScale t) (packetCoeff (mellinScale t) τ)
  have hJ : ∀ᶠ z : ℂ in 𝓝 0,
      HasSum (fun n : ℕ => z^n * linearCoeff s (linearCoeff (s+1) u) n)
        (rankJ (s-z)) := by
    filter_upwards [rankM_expansion t ht τ] with z hz
    rw [rankJ, show s-z+1 = s+1-z by ring, mul_assoc]
    exact linearCoeff_sum s (linearCoeff_sum (s+1) hz)
  have hd := derivative_coeff_germ (F := fun z => rankJ (s-z))
    (u := linearCoeff s (linearCoeff (s+1) u)) hJ
  filter_upwards [hd] with z hz
  rw [deriv_comp_const_sub] at hz
  simp only [derivative_row_eq] at hz
  exact hz

end AttackOnTPC.RHTPC
