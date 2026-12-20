import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Laplace
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Shell
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The coefficient c contains neither a logarithm nor a square-root factor.
Both enter the source mass exactly once. Use rational primes even at
ramified places. The heat kernel and its optional truncation share a cutoff.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

open MeasureTheory
open scoped Classical

def radius (p : Nat.Primes) : ℝ := Real.sqrt (5 * Real.log (p.val : ℝ))

def source (c : Nat.Primes → ℝ) (p : Nat.Primes) : ℝ :=
  c p * Real.log (p.val : ℝ) / Real.sqrt (p.val : ℝ)

def potential (c : Nat.Primes → ℝ) (s : Finset Nat.Primes) (r : ℝ) : ℝ :=
  ∑ p ∈ s, source c p * shell (radius p) r

theorem radius_pos (p : Nat.Primes) : 0 < radius p :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) p.property.log_pos)

theorem radius_sq (p : Nat.Primes) : radius p ^ 2 = 5 * Real.log (p.val : ℝ) :=
  Real.sq_sqrt (mul_nonneg (by norm_num) p.property.log_pos.le)

theorem potential_eq (c : Nat.Primes → ℝ) (s : Finset Nat.Primes) (r : ℝ) :
    potential c s r = (1 / (20 * Real.pi ^ 2)) *
      ∑ p ∈ s, if radius p < r then c p / Real.sqrt (p.val : ℝ) *
        (1 - 5 * Real.log (p.val : ℝ) / r^2) else 0 := by
  unfold potential
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : radius p < r
  · rw [shell_outside (radius_pos p) hp.le, radius_sq, if_pos hp, source]
    have hn : Real.log (p.val : ℝ) ≠ 0 := p.property.log_pos.ne'
    have hr := ((radius_pos p).trans hp).ne'
    have hs := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.property.pos : (0 : ℝ) < p.val)).ne'
    field_simp [Real.pi_ne_zero, hn, hr, hs]
    <;> ring
  · rw [shell_inside (le_of_not_gt hp), if_neg hp, mul_zero, mul_zero]

theorem potential_weak (c : Nat.Primes → ℝ) (s : Finset Nat.Primes) {B : ℝ}
    (hB : ∀ p ∈ s, radius p ≤ B)
    (φ : ℝ → ℝ) (hd : Differentiable ℝ φ) (hc : Continuous (deriv φ)) (hφ : φ B = 0) :
    -(∫ r in (0 : ℝ)..B, flux (potential c s) r * deriv φ r) =
      ∑ p ∈ s, source c p * φ (radius p) :=
  shellSum_weak s (source c) radius (fun p hp => ⟨radius_pos p, hB p hp⟩) φ hd hc hφ

def sites (t : ℝ) : Finset (ℕ × Nat.Primes) :=
  ((Finset.range (⌊16 * t / Real.log 2⌋₊ + 1)) ×ˢ
    ((Finset.range (⌊Real.exp (16 * t)⌋₊ + 1)).subtype Nat.Prime)).filter
      fun x => 1 ≤ x.1 ∧ (x.1 : ℝ) * Real.log (x.2.val : ℝ) ≤ 16*t

theorem mem_sites (t : ℝ) (j : ℕ) (p : Nat.Primes) :
    (j,p) ∈ sites t ↔ 1 ≤ j ∧ (j : ℝ) * Real.log (p.val : ℝ) ≤ 16*t := by
  unfold sites
  -- Finset.subtype uses the underlying subtype in both the product and its filter.
  delta Nat.Primes at p ⊢
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
  have h2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast h.1
  apply Finset.mem_product.mpr
  constructor
  · rw [Finset.mem_range_succ_iff, Nat.le_floor_iff' (Nat.ne_of_gt h.1),
      le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h2)
      (Nat.cast_nonneg j)).trans h.2
  · rw [Finset.mem_subtype, Finset.mem_range_succ_iff, Nat.le_floor_iff' p.property.ne_zero]
    apply (Real.log_le_iff_le_exp hp).mp
    exact (le_mul_of_one_le_left p.property.log_pos.le hj).trans h.2

def readWith (K : ℝ → ℝ → ℝ) (c : Nat.Primes → ℝ) (t : ℝ) : ℝ :=
  ∑ x ∈ sites t, (x.1 : ℝ) / 2 ^ x.1 * source c x.2 *
    K t ((x.1 : ℝ) * Real.log (x.2.val : ℝ))

def shortKernel (t y : ℝ) : ℝ :=
  t * Real.exp (-t - y) * ∑ q ∈ Finset.range (⌊32*t⌋₊+1), kernelTerm t y q

def samples (c : Nat.Primes → ℝ) (n : ℕ) : ℝ := readWith kernel c n

def finiteSamples (c : Nat.Primes → ℝ) (n : ℕ) : ℝ := readWith shortKernel c n

theorem shortKernel_bounds {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) :
    0 ≤ shortKernel t y ∧ shortKernel t y ≤ kernel t y := by
  have hh := mul_nonneg ht (Real.exp_pos (-t-y)).le
  exact ⟨mul_nonneg hh (Finset.sum_nonneg fun q _ => kernelTerm_nonneg ht hy q),
    mul_le_mul_of_nonneg_left ((kernel_summable ht hy).sum_le_tsum _
      (fun q _ => kernelTerm_nonneg ht hy q)) hh⟩

theorem readWith_zero (K : ℝ → ℝ → ℝ) (t : ℝ) : readWith K 0 t = 0 := by
  simp [readWith, source]

theorem samples_nonneg {c : Nat.Primes → ℝ} (hc : ∀ p, 0 ≤ c p) (n : ℕ) :
    0 ≤ samples c n := by
  refine Finset.sum_nonneg fun x _ => ?_
  have hlog := x.2.property.log_pos
  have hweight : 0 ≤ source c x.2 :=
    div_nonneg (mul_nonneg (hc _) hlog.le) (Real.sqrt_nonneg _)
  exact mul_nonneg (mul_nonneg (by positivity) hweight)
    (kernel_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hlog.le))

#print axioms potential_eq
#print axioms potential_weak
#print axioms mem_sites
#print axioms shortKernel_bounds

end Secondgen.Admission.OddURH.RadialHeat

end
