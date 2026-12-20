import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Kernel

/-! # Shared real shells and positive series on the time half-line. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

open Secondgen.Admission.OddURH.RadialHeat MeasureTheory Set

def pois (x : ℝ) (q : ℕ) : ℝ := x ^ q / (q.factorial : ℝ)

def atom (q : ℕ) (t : ℝ) : ℝ :=
  t * Real.exp (-t) * (2 * t) ^ q / ((q + 1).factorial : ℝ)

def overlap (q r : ℕ) : ℝ :=
  ((q + r + 1).factorial : ℝ) / (((q + 1).factorial : ℝ) * ((r + 1).factorial : ℝ))

def pairSeries (x y : ℝ) (n : ℕ) : ℝ :=
  (x * y) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))

theorem pois_nonneg {x : ℝ} (hx : 0 ≤ x) (q : ℕ) : 0 ≤ pois x q := by
  unfold pois
  positivity

theorem atom_nonneg (q : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ atom q t := by
  unfold atom
  positivity

theorem pairSeries_summable {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Summable (pairSeries x y) :=
  kernel_summable hx hy

theorem kernel_expansion {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    HasSum (fun q => pois (x / 2) q * atom q t) (Real.exp x * kernel t x) := by
  have he : Real.exp x * kernel t x =
      t * Real.exp (-t) * ∑' q, kernelTerm t x q := by
    unfold kernel
    rw [← mul_assoc, mul_left_comm (Real.exp x) t, ← Real.exp_add,
      show x + (-t - x) = -t by ring]
  rw [he]
  refine ((kernel_summable ht.le hx).hasSum.mul_left (t * Real.exp (-t))).congr_fun ?_
  intro q
  change pois (x / 2) q * atom q t = t * Real.exp (-t) * kernelTerm t x q
  unfold pois atom kernelTerm
  rw [div_mul_div_comm, mul_left_comm ((x / 2) ^ q) (t * Real.exp (-t)),
    ← mul_pow, show x / 2 * (2 * t) = t * x by ring, ← mul_div_assoc]

/-- Summing integrable nonnegative terms. At zero total mass, each term
vanishes almost everywhere. -/
theorem integrate_series {F : ℕ → ℝ → ℝ} {a : ℝ}
    (hi : ∀ q, IntegrableOn (F q) (Ioi 0))
    (hn : ∀ q t, 0 < t → 0 ≤ F q t)
    (hs : HasSum (fun q => ∫ t : ℝ in Ioi 0, F q t) a) :
    IntegrableOn (fun t => ∑' q, F q t) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, ∑' q, F q t) = a := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hnorm : (fun q => ∫ t : ℝ in Ioi 0, ‖F q t‖) =
      (fun q => ∫ t : ℝ in Ioi 0, F q t) := by
    funext q
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => Real.norm_of_nonneg (hn q t ht))
  have hs' : Summable (fun q => ∫ t : ℝ in Ioi 0, ‖F q t‖) := by
    rw [hnorm]
    exact hs.summable
  have he : (∫ t : ℝ in Ioi 0, ∑' q, F q t) = a :=
    (hasSum_integral_of_summable_integral_norm
      (μ := μ) (F := F) hi hs').unique hs
  refine ⟨?_, he⟩
  change Integrable (fun t => ∑' q, F q t) μ
  by_cases ha : a = 0
  · have hn' (q : ℕ) : 0 ≤ᵐ[μ] F q := by
      have hm : ∀ᵐ t ∂μ, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
      filter_upwards [hm] with t ht using hn q t ht
    have hz (q : ℕ) : F q =ᵐ[μ] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae (hn' q) (hi q)).mp
      refine le_antisymm ?_ (integral_nonneg_of_ae (hn' q))
      exact (le_hasSum hs q (fun k _ => integral_nonneg_of_ae (hn' k))).trans ha.le
    apply (integrable_zero ℝ ℝ μ).congr
    have hzero : ∀ᵐ t ∂μ, ∀ q, F q t = 0 := ae_all_iff.mpr hz
    filter_upwards [hzero] with t ht
    change 0 = ∑' q, F q t
    simp [ht]
  · apply Integrable.of_integral_ne_zero
    exact fun hz => ha (he.symm.trans hz)

end PrimeRadialHeatIsometry

end
