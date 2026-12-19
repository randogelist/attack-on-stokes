import PreLean.Spine.Admission.PAHVRBRExactBound
import PreLean.Spine.Admission.PAHVRBRFast
import PreLean.Spine.Admission.PAHVRBRCubeSummable

/-!
# Absolute summability with all polynomial weights

The exact series decays geometrically in d for N ≤ (d + 2)^3.
With the enlarged arithmetic cutoff, 4d ≤ N also absorbs the cost
of applying the shifts to the approximation error.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

theorem brShift_fast_error (p : Poly) :
    ∀ᶠ N in atTop, ∀ d : ℕ, 4 * d ≤ N →
      ‖brShift d (brFast p) N - brShift d (brExact p) N‖ ≤ (3 / 4 : ℝ) ^ d := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (brFast_eventual_bound p)
  filter_upwards [eventually_ge_atTop B] with N hN
  intro d hd
  have he := brShift_bound (fun i => brFast p i - brExact p i) 1 (1 / 2)
    (by norm_num) B (fun i hi => by rw [one_mul]; exact hB i hi) d N hN
  rw [brShift_sub, one_mul] at he
  refine he.trans ?_
  calc
    _ ≤ 4 ^ d * (1 / 2 : ℝ) ^ (4 * d) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) (by positivity)
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) d

theorem brShift_fast_cube (p : Poly) :
    ∀ᶠ N in atTop, ∀ d : ℕ, N ≤ (d + 2) ^ 3 → 4 * d ≤ N →
      ‖brShift d (brFast p) N‖ ≤ (1 + 9 * brMass p) * (3 / 4 : ℝ) ^ d := by
  filter_upwards [brShift_fast_error p] with N hN
  intro d hc hd
  rw [add_mul, one_mul]
  exact (norm_le_norm_sub_add (brShift d (brFast p) N) (brShift d (brExact p) N)).trans
    (add_le_add (hN d hd) (brShift_exact_cube p d N hc))

private theorem brWeighted_summable (v : ℕ → ℂ) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hc : ∀ᶠ N in atTop, N ≤ (d N + 2) ^ 3) (C : ℝ)
    (hb : ∀ᶠ N in atTop, ‖v N‖ ≤ C * (3 / 4 : ℝ) ^ d N) (k : ℕ) :
    Summable (fun N : ℕ => (N : ℝ) ^ k * ‖v N‖) := by
  refine Summable.of_norm_bounded_eventually_nat ((brCube_summable d hd hc k).mul_left C) ?_
  filter_upwards [hb] with N hN
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ k * ‖v N‖), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hN (by positivity)

theorem brShift_exact_summable (p : Poly) (d : ℕ → ℕ)
    (hc : ∀ᶠ N in atTop, N ≤ (d N + 2) ^ 3) (k : ℕ) :
    Summable (fun N : ℕ => (N : ℝ) ^ k * ‖brShift (d N) (brExact p) N‖) :=
  brWeighted_summable (fun N => brShift (d N) (brExact p) N) d (brCube_tendsto d hc) hc (9 * brMass p)
    (hc.mono fun N hN => brShift_exact_cube p (d N) N hN) k

theorem brShift_fast_summable (p : Poly) (d : ℕ → ℕ)
    (hc : ∀ᶠ N in atTop, N ≤ (d N + 2) ^ 3) (hu : ∀ᶠ N in atTop, 4 * d N ≤ N) (k : ℕ) :
    Summable (fun N : ℕ => (N : ℝ) ^ k * ‖brShift (d N) (brFast p) N‖) := by
  refine brWeighted_summable (fun N => brShift (d N) (brFast p) N) d (brCube_tendsto d hc) hc
    (1 + 9 * brMass p) ?_ k
  filter_upwards [hc, hu, brShift_fast_cube p] with N hcN huN hN
  exact hN (d N) hcN huN

/-- An explicit schedule works for all fixed polynomials and all polynomial weights. -/
theorem brShift_fast_sqrt_summable (p : Poly) (k : ℕ) :
    Summable (fun N : ℕ => (N : ℝ) ^ k * ‖brShift (Nat.sqrt N) (brFast p) N‖) :=
  brShift_fast_summable p Nat.sqrt brSqrt_cube.1 brSqrt_cube.2 k

theorem brShift_fast_sqrt_limit (p : Poly) :
    Tendsto (fun N => brShift (Nat.sqrt N) (brFast p) N) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [pow_zero, one_mul] using (brShift_fast_sqrt_summable p 0).tendsto_atTop_zero

end Secondgen.Admission
