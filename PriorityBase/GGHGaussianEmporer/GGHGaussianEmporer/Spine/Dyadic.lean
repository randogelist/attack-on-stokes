import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BX16. From little-o Hermite block mass to small rotations

The inputs concern one fixed physical window after taking the spatial limits.
The dyadic subsequence k = 2^n suffices for any obstruction valid for every k.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace GGHGaussianEmporer.Dyadic

/-- The scaled rotation response at k = 2^n. -/
def small (V : ℕ → ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ n * V (2 ^ n)

/-- The normalized mass of the Hermite degrees 2^j ≤ q < 2^(j+1). -/
def scaled (B : ℕ → ℝ) (j : ℕ) : ℝ := Real.sqrt ((2 : ℝ) ^ j) * B j

/-- Block expansion supplied by the Gaussian calculation. The term u n j
includes the factor k = 2^n. From (38) and the cosine estimate one may take
C = max 8 (2π²). The estimate is per block, uniformly in n and j. -/
structure MehlerBound (B V : ℕ → ℝ) : Prop where
  blocks_nonneg : ∀ j, 0 ≤ B j
  nonneg : ∀ n, 0 ≤ small V n
  expansion : ∃ (C : ℝ) (u : ℕ → ℕ → ℝ), 0 < C ∧
    (∀ n, Tendsto (fun M => ∑ j ∈ Finset.range M, u n j) atTop (𝓝 (small V n))) ∧
    (∀ n j, u n j ≤ C * (min ((2 : ℝ) ^ j / (2 : ℝ) ^ n) ((2 : ℝ) ^ n) * B j))

private def ratio : ℝ := (Real.sqrt 2)⁻¹

private theorem ratio_pos : 0 < ratio := by
  unfold ratio
  positivity

private theorem ratio_lt : ratio < 1 := by
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  unfold ratio
  rw [inv_eq_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2), one_mul]
  exact hs

private def weight (x j : ℕ) : ℝ := ratio ^ ((x - j) + (j - x))

private theorem weight_nonneg (x j : ℕ) : 0 ≤ weight x j :=
  pow_nonneg ratio_pos.le _

private theorem even_pow (n : ℕ) : (Real.sqrt 2) ^ (2 * n) = (2 : ℝ) ^ n := by
  rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem sqrt_pow_two (j : ℕ) :
    Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
  have he : (2 : ℝ) ^ j = ((Real.sqrt 2) ^ j) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm j 2, even_pow]
  rw [he, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.sqrt 2) ^ j)]

/-- The crossover occurs at j = 2n. -/
private theorem block_weight {B : ℕ → ℝ} (n j : ℕ) (hb : 0 ≤ B j) :
    min ((2 : ℝ) ^ j / (2 : ℝ) ^ n) ((2 : ℝ) ^ n) * B j ≤
      weight (2 * n) j * scaled B j := by
  unfold weight ratio scaled
  rw [sqrt_pow_two, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hb
  rw [inv_pow, inv_mul_eq_div]
  rcases le_total j (2 * n) with hj | hj
  · refine (min_le_left _ _).trans (le_of_eq ?_)
    rw [Nat.sub_eq_zero_of_le hj, Nat.add_zero, ← even_pow j, ← even_pow n]
    refine (div_eq_div_iff ?_ ?_).2 ?_
    · positivity
    · positivity
    · rw [← pow_add, ← pow_add]
      congr 1
      omega
  · refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [Nat.sub_eq_zero_of_le hj, Nat.zero_add, ← even_pow n]
    refine (eq_div_iff ?_).2 ?_
    · positivity
    · rw [← pow_add, Nat.add_sub_of_le hj]

private def geomCap : ℝ := 1 / (1 - ratio)

private theorem geomCap_pos : 0 < geomCap := one_div_pos.mpr (sub_pos.mpr ratio_lt)

private theorem geom_bound (m : ℕ) :
    (∑ j ∈ Finset.range m, ratio ^ j) ≤ geomCap := by
  have he : (∑ j ∈ Finset.range m, ratio ^ j) * (1 - ratio) = 1 - ratio ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  unfold geomCap
  apply (le_div_iff₀ (sub_pos.mpr ratio_lt)).2
  rw [he]
  exact sub_le_self _ (pow_nonneg ratio_pos.le _)

private theorem two_sides (x m : ℕ) :
    (∑ j ∈ Finset.range m, weight x j) ≤
      geomCap + ∑ j ∈ Finset.range (x + 1), ratio ^ j := by
  induction x generalizing m with
  | zero =>
    have h : (∑ j ∈ Finset.range m, weight 0 j) ≤ geomCap := by
      simpa [weight] using geom_bound m
    exact h.trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => pow_nonneg ratio_pos.le _))
  | succ x ih =>
    cases m with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact add_nonneg geomCap_pos.le
        (Finset.sum_nonneg fun _ _ => pow_nonneg ratio_pos.le _)
    | succ m =>
      have hs (j : ℕ) : weight (x + 1) (j + 1) = weight x j := by
        simp [weight, Nat.succ_sub_succ_eq_sub]
      have hz : weight (x + 1) 0 = ratio ^ (x + 1) := by simp [weight]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [hs, hz]
      linarith [ih m]

private theorem weight_bound (x m : ℕ) :
    (∑ j ∈ Finset.range m, weight x j) ≤ geomCap + geomCap :=
  (two_sides x m).trans (by linarith [geom_bound (x + 1)])

private theorem weight_vanish (j : ℕ) :
    Tendsto (fun n : ℕ => weight (2 * n) j) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (2 * n - j) + (j - 2 * n)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (j + b)] with n hn
    omega
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt).comp hi

private theorem prefix_vanish (g : ℕ → ℝ) (J : ℕ) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range J, weight (2 * n) j * g j) atTop (𝓝 0) := by
  induction J with
  | zero =>
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | succ J ih =>
    simp only [Finset.sum_range_succ]
    simpa only [zero_mul, add_zero] using ih.add ((weight_vanish J).mul_const (g J))

private theorem split_estimate {g : ℕ → ℝ} {J M : ℕ} {η : ℝ}
    (x : ℕ) (hη : 0 < η) (ht : ∀ j ≥ J, g j < η) (hm : J ≤ M) :
    (∑ j ∈ Finset.range M, weight x j * g j) ≤
      (∑ j ∈ Finset.range J, weight x j * g j) + (geomCap + geomCap) * η := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsum : (∑ j ∈ Finset.range k, weight x (J + j)) ≤ geomCap + geomCap := by
    have h := weight_bound x (J + k)
    rw [Finset.sum_range_add] at h
    exact (le_add_of_nonneg_left
      (Finset.sum_nonneg fun j _ => weight_nonneg x j)).trans h
  rw [Finset.sum_range_add]
  refine add_le_add le_rfl ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum hη.le)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (ht (J + j) (Nat.le_add_right J j)).le (weight_nonneg _ _)

/-- Dyadic block decay implies k V_k → 0 along k = 2^n. -/
theorem rotation_decay {B V : ℕ → ℝ} (h : MehlerBound B V)
    (hb : Tendsto (scaled B) atTop (𝓝 0)) :
    Tendsto (small V) atTop (𝓝 0) := by
  obtain ⟨C, u, hc, hlim, hu⟩ := h.expansion
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  let K := geomCap + geomCap
  have hK : 0 < K := add_pos geomCap_pos geomCap_pos
  have hd : 0 < C * (1 + K) := by positivity
  let η := ε / (C * (1 + K))
  have hη : 0 < η := div_pos hε hd
  have htail : ∀ᶠ j in atTop, scaled B j < η := hb.eventually (Iio_mem_nhds hη)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 htail
  filter_upwards [(prefix_vanish (scaled B) J).eventually (Iio_mem_nhds hη)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.nonneg n)]
  let p := ∑ j ∈ Finset.range J, weight (2 * n) j * scaled B j
  have hp : p < η := hn
  have hmajor : small V n ≤ C * (p + K * η) := by
    refine le_of_tendsto (hlim n) ?_
    filter_upwards [eventually_ge_atTop J] with M hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (split_estimate (g := scaled B) (2 * n) hη hJ hm) hc.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      (hu n j).trans (mul_le_mul_of_nonneg_left (block_weight n j (h.blocks_nonneg j)) hc.le)
  calc
    small V n ≤ C * (p + K * η) := hmajor
    _ < C * (η + K * η) := mul_lt_mul_of_pos_left (by linarith) hc
    _ = η * (C * (1 + K)) := by ring
    _ = ε := div_mul_cancel₀ ε hd.ne'

/-- Any nonnegative lower obstruction for these responses must vanish. -/
theorem obstruction_zero {B V : ℕ → ℝ} {a : ℝ} (h : MehlerBound B V)
    (hb : Tendsto (scaled B) atTop (𝓝 0)) (ha : 0 ≤ a)
    (hl : ∀ n, a ≤ small V n) : a = 0 :=
  le_antisymm (ge_of_tendsto (rotation_decay h hb) (Eventually.of_forall hl)) ha

end GGHGaussianEmporer.Dyadic

end
