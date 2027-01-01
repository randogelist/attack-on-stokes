/- Adapted from Level.Descent.Density.Mean by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Abel
public import FrozenDescent.Density.Uniform

/-! A periodic weight of mean 1/2 contributes half the logarithmic length. -/

@[expose] public section
namespace CollatzLocal.Descent
open Filter Topology Finset
variable {F : ℕ → Prop} {g : ℕ → ℝ} {p u v : ℕ}

theorem interval_averages (hf : Stable F) (hg : PeriodMean g p (1/2))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, n ≤ x → x ≤ 6*n →
      |ratioSum (fun i => lamp F i * g i) x - average F n / 2| ≤ 2*ε := by
  have hp := Metric.tendsto_nhds.1 (periodic_error hf hg).ratio ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_ge_atTop N, uniform_average hf he] with n hn hu x hx hy
  have h := hN x (hn.trans hx)
  rw [Real.dist_eq,sub_zero,sub_div,mul_div_assoc] at h
  change |measured F g x / x - 1/2 * average F x| < ε at h
  change |measured F g x / x - average F n / 2| ≤ _
  have e := abs_le.mp (hu x hx hy)
  exact abs_le.mpr (by constructor <;> linarith only [he,e,abs_lt.mp h])

theorem interval_limit (hf : Stable F) (hg : PeriodMean g p (1/2)) (hu : 1 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 6) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Ico (u*n) (v*n), lamp F i * g i / i) -
      average F n / 2 * (Real.log v - Real.log u)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε / 20
  have hd : 0 < δ := by unfold δ; positivity
  have hh : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [interval_averages hf hg hd, hh.eventually (gt_mem_nhds hd),
    eventually_gt_atTop (0:ℕ)] with n hn hn' hp
  have ha : n ≤ u*n := Nat.le_mul_of_pos_left _ hu
  have hab : u*n ≤ v*n := Nat.mul_le_mul_right _ huv
  have hb : v*n ≤ 6*n := Nat.mul_le_mul_right _ hv
  have h1 := abel_error _ hp ha hab hb (by positivity) hn
  have h2 := harmonic_error (hp.trans_le ha) hab
  have hv' := hu.trans huv
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),add_sub_add_right_eq_sub] at h2
  have h3 := h2.trans ((one_div_le_one_div_of_le (by positivity : (0:ℝ) < n)
    (by exact_mod_cast ha : (n:ℝ) ≤ (u:ℝ)*n)).trans (le_of_lt hn'))
  have h4 : |average F n / 2 * (octaveMass (u*n) (v*n) - (Real.log v - Real.log u))| ≤ δ := by
    rw [abs_mul,abs_of_nonneg (by linarith [(average_mem F n).1] : (0:ℝ) ≤ average F n / 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(average_mem F n).2])).trans h3
  rw [Real.dist_eq,sub_zero]
  rw [mul_sub] at h4
  refine lt_of_le_of_lt (abs_sub_le _ (average F n / 2 * octaveMass (u*n) (v*n)) _) ?_
  linarith only [h1,h4,show ε = 20*δ by unfold δ; ring,hd]

end CollatzLocal.Descent
end
