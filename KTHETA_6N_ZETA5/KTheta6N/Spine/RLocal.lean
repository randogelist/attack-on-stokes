import KTheta6N.Spine.N3RateCell
import KTheta6N.Spine.KTArchEnergy

/-!
The monotone floor component of the actual middle-rate comparison.
The discrepancy between the integral model and its discrete quotient sum is
uniformly at most 1295. This module does not bound the deficit-class mesh,
identify the rational certificate with the real profile, or prove the prime
sum limit. The candidate has not been compiled or audited.
-/

open Finset MeasureTheory Set intervalIntegral
open scoped BigOperators
namespace KTheta.RateLocal
noncomputable section

/-- A monotone function differs from its left-endpoint sum by at most its
full endpoint increment. -/
theorem monotone_integral_sub_left_sum (f : ℝ → ℝ) (m : ℕ)
    (hf : MonotoneOn f (Set.Icc 0 (m:ℝ))) :
    0 ≤ (∫ t in (0:ℝ)..(m:ℝ), f t) - ∑ j ∈ Finset.range m, f (j:ℝ) ∧
    (∫ t in (0:ℝ)..(m:ℝ), f t) - ∑ j ∈ Finset.range m, f (j:ℝ) ≤
      f (m:ℝ) - f 0 := by
  have hf' : MonotoneOn f (Set.Icc 0 (0 + (m:ℝ))) := by
    simpa only [zero_add] using hf
  have hleft := hf'.sum_le_integral
  have hright := hf'.integral_le_sum
  simp only [zero_add] at hleft hright
  have hshift : (∑ j ∈ Finset.range m, f ((j+1:ℕ):ℝ)) + f 0 =
      (∑ j ∈ Finset.range m, f (j:ℝ)) + f (m:ℝ) := by
    have h := Finset.sum_range_succ' (fun j : ℕ => f (j:ℝ)) m
    rw [Finset.sum_range_succ] at h
    simpa only [Nat.cast_zero, Nat.succ_eq_add_one, add_comm] using h.symm
  constructor <;> linarith

/-- The real-floor sampling function for a positive natural modulus is
monotone. -/
theorem quotient_floor_monotone (p : ℕ) (hp : 0 < p) :
    Monotone (fun t : ℝ => ((⌊2*t/(p:ℝ)⌋ : ℤ) : ℝ)) := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  intro a b hab
  have harg : 2*a/(p:ℝ) ≤ 2*b/(p:ℝ) := by gcongr
  have hint : (⌊2*a/(p:ℝ)⌋ : ℤ) ≤ ⌊2*b/(p:ℝ)⌋ :=
    Int.le_floor.mpr ((Int.floor_le _).trans harg)
  change ((⌊2*a/(p:ℝ)⌋ : ℤ) : ℝ) ≤ ((⌊2*b/(p:ℝ)⌋ : ℤ) : ℝ)
  exact_mod_cast hint

/-- Exact rescaling of the actual real quotient integral from the frozen
middle profile to the unit-mesh integral. -/
theorem quotient_integral_rescale (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    (n:ℝ) * NextProof.Rate.quotientIntegral ((n:ℝ)/(p:ℝ)) =
      ∫ t in (0:ℝ)..((6*n:ℕ):ℝ), ((⌊2*t/(p:ℝ)⌋ : ℤ) : ℝ) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hend : ((6*n:ℕ):ℝ)/(n:ℝ) = 6 := by
    push_cast
    field_simp [hnR.ne']
  have hsub := intervalIntegral.integral_comp_div
    (fun u : ℝ => ((⌊2*((n:ℝ)/(p:ℝ))*u⌋ : ℤ) : ℝ))
    (a := 0) (b := ((6*n:ℕ):ℝ)) hnR.ne'
  simp only [zero_div] at hsub
  rw [hend] at hsub
  have hfun : (fun t : ℝ => ((⌊2*((n:ℝ)/(p:ℝ))*(t/(n:ℝ))⌋ : ℤ) : ℝ)) =
      (fun t : ℝ => ((⌊2*t/(p:ℝ)⌋ : ℤ) : ℝ)) := by
    funext t
    have harg : 2*((n:ℝ)/(p:ℝ))*(t/(n:ℝ)) = 2*t/(p:ℝ) := by
      field_simp [hnR.ne', hpR.ne'] <;> ring
    rw [harg]
  change (∫ t in (0:ℝ)..((6*n:ℕ):ℝ),
      ((⌊2*((n:ℝ)/(p:ℝ))*(t/(n:ℝ))⌋ : ℤ) : ℝ)) =
    (n:ℝ) • (∫ u in (0:ℝ)..6,
      ((⌊2*((n:ℝ)/(p:ℝ))*u⌋ : ℤ) : ℝ)) at hsub
  rw [hfun] at hsub
  simpa only [smul_eq_mul, NextProof.Rate.quotientIntegral] using hsub.symm

/-- In the entire middle-prime window, the quotient-integral sampling
error is nonnegative and bounded independently of n and p. -/
theorem quotient_riemann_error (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hband : n < 108*p) :
    0 ≤ (n:ℝ) * NextProof.Rate.quotientIntegral ((n:ℝ)/(p:ℝ)) -
      ∑ j ∈ Finset.range (6*n), ((⌊2*(j:ℝ)/(p:ℝ)⌋ : ℤ) : ℝ) ∧
    (n:ℝ) * NextProof.Rate.quotientIntegral ((n:ℝ)/(p:ℝ)) -
      ∑ j ∈ Finset.range (6*n), ((⌊2*(j:ℝ)/(p:ℝ)⌋ : ℤ) : ℝ) ≤ 1295 := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hnBand : (n:ℝ) < 108*(p:ℝ) := by exact_mod_cast hband
  let f : ℝ → ℝ := fun t => ((⌊2*t/(p:ℝ)⌋ : ℤ) : ℝ)
  have hf : MonotoneOn f (Set.Icc 0 ((6*n:ℕ):ℝ)) := by
    exact (quotient_floor_monotone p hp).monotoneOn _
  have h := monotone_integral_sub_left_sum f (6*n) hf
  have hf0 : f 0 = 0 := by simp [f]
  have hreal : 2*((6*n:ℕ):ℝ)/(p:ℝ) < 1296 := by
    apply (div_lt_iff₀ hpR).2
    push_cast
    linarith
  have hfloor : (⌊2*((6*n:ℕ):ℝ)/(p:ℝ)⌋ : ℤ) ≤ 1295 := by
    have hlt : (⌊2*((6*n:ℕ):ℝ)/(p:ℝ)⌋ : ℤ) < 1296 :=
      Int.floor_lt.mpr (by exact_mod_cast hreal)
    omega
  have hfloorR : f ((6*n:ℕ):ℝ) ≤ 1295 := by
    dsimp [f]
    exact_mod_cast hfloor
  dsimp [f] at h
  rw [← quotient_integral_rescale n p hn hp] at h
  dsimp [f] at hf0 hfloorR
  constructor <;> linarith [h.1, h.2]

/-- Each real floor sample is exactly the natural quotient appearing in the
actual one-digit factorial formula. -/
theorem quotient_floor_nat (j p : ℕ) :
    ((⌊2*(j:ℝ)/(p:ℝ)⌋ : ℤ) : ℝ) = (((2*j)/p : ℕ) : ℝ) := by
  have hmul : 2*(j:ℝ) = ((2*j:ℕ):ℝ) := by push_cast; ring
  rw [hmul, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv] <;> norm_cast

/-- The zero term vanishes, so the left Riemann sum is the exact finite
quotient sum used by the audited sigma identity. -/
theorem quotient_samples_eq_sigma_sum (n p : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.range (6*n), ((⌊2*(j:ℝ)/(p:ℝ)⌋ : ℤ) : ℝ)) =
      ∑ j ∈ Finset.Ico 1 (6*n), (((2*j)/p : ℕ) : ℝ) := by
  simp_rw [quotient_floor_nat]
  have hpositive : 0 < 6*n := Nat.mul_pos (by decide) hn
  have hrange : Finset.range (6*n) = insert 0 (Finset.Ico 1 (6*n)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp

/-- Uniform discrepancy for the actual quotient sum in the sigma formula.
This is one component, not the full local comparison. -/
theorem actual_quotient_error (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hband : n < 108*p) :
    0 ≤ (n:ℝ) * NextProof.Rate.quotientIntegral ((n:ℝ)/(p:ℝ)) -
      ∑ j ∈ Finset.Ico 1 (6*n), (((2*j)/p : ℕ) : ℝ) ∧
    (n:ℝ) * NextProof.Rate.quotientIntegral ((n:ℝ)/(p:ℝ)) -
      ∑ j ∈ Finset.Ico 1 (6*n), (((2*j)/p : ℕ) : ℝ) ≤ 1295 := by
  simpa only [quotient_samples_eq_sigma_sum n p hn] using
    quotient_riemann_error n p hn hp hband

end
end KTheta.RateLocal
