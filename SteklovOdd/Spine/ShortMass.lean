import Spine.HarmonicTrial
import Spine.HarmonicEnvelope

/-! Uniform in all coefficients of a prescribed degree, with a polynomial
cutoff in the degree. The profile also has infinite right slope at zero. -/

namespace SteklovOdd

open Set Filter Topology

theorem oddCosRecip_div_at_zero :
    Tendsto (fun t => oddCosRecip t / t) (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt b
  let K : ℕ := 2 ^ (16*N)
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hh : b ≤ 3 / 2 * oddHarmonic K := by
    have hu : 4 * (N : ℝ) ≤ oddHarmonic K := oddHarmonic_ge N
    linarith only [hu, hN, (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
  have he : Iio (min 1 (1/6/(K : ℝ))) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (lt_min zero_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 6) hk)))
  filter_upwards [self_mem_nhdsWithin, he] with t ht ht'
  have ht₀ : 0 < t := ht
  obtain ⟨hu,hs⟩ := lt_min_iff.mp (mem_Iio.mp ht')
  have hc : (K : ℝ)*t ≤ 1 / 6 := by rw [mul_comm]; exact ((lt_div_iff₀ hk).mp hs).le
  apply (le_div_iff₀ ht₀).mpr
  linarith only [mul_le_mul_of_nonneg_right hh ht₀.le, oddHarmonic_bound ⟨ht₀, hu⟩ hc]

theorem short_excess {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ)
    {N : ℕ} (hn : 0 < N) (hs : 48 * (N : ℝ)^3 * t ≤ 1) :
    excessCost (halfSeries v N) t 0 (halfEnvelope v N ^ 2) ≤ oddCosRecip t * halfCost v N := by
  have hc : (((2*N)^3 : ℕ) : ℝ) * t ≤ 1 / 6 := by
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hs]
  apply harmonic_envelope_excess ht
  linarith only [oddHarmonic_bound ht hc, mul_le_mul_of_nonneg_left (oddHarmonic_cube hn) ht.1.le]

theorem finiteExcess_short {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ)
    {N : ℕ} (hn : 0 < N) (hs : 48 * (N : ℝ)^3 * t ≤ 1) (ε : ℚ) (hε : 0 < ε) :
    ∃ (d q : ℚ) (n M : ℕ) (b : Fin M → ℚ), 0 ≤ q ∧ 0 < n ∧
      0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      sampledExcess v N t d q n <
        matrixRatio t (fun i => (b i : ℝ)) * halfCost v N + ε :=
  exists_finite_excess ht v N (excess_approx v N (sq_nonneg _) (short_excess ht v hn hs)) ε hε

end SteklovOdd
