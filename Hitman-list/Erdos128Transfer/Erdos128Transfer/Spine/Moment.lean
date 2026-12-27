import Erdos128Transfer.Spine.Weighted

/-! A square-completion route to (30), with no spectral decomposition.
The pointwise inequality is summed over all ordered pairs. -/
noncomputable section
open Finset
namespace Erdos128Transfer.Graph
variable {ι : Type*} [Fintype ι]

private theorem scalar_square (a x y t : ℝ) (ha : a = 0 ∨ a = 1) (ht : 0 ≤ t) :
    0 ≤ t * (a * x * y) + t^2 * a +
      (x^2 * y^2 - (x * |x|) * (y * |y|))/8 := by
  have he : x * |x| * (y * |y|) = (x*y) * |x*y| := by rw [abs_mul]; ring
  rw [he, ← mul_pow]
  rcases le_total 0 (x*y) with hp | hn
  · rw [abs_of_nonneg hp]
    rcases ha with rfl | rfl
    · nlinarith
    · nlinarith [mul_nonneg ht hp]
  · rw [abs_of_nonpos hn]
    rcases ha with rfl | rfl
    · nlinarith [sq_nonneg (x*y)]
    · nlinarith [sq_nonneg (t + x*y/2)]

private theorem double_prod (g : ι → ℝ) :
    (∑ i, ∑ j, g i * g j) = (∑ i, g i)^2 := by
  rw [pow_two, sum_mul]
  simp only [mul_sum]

variable (G : Graph ι)

private theorem young_sum {v : ι → ℝ} (hv : 0 ≤ v) (f : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t * G.pair (fun i => v i * f i) (fun i => v i * f i) +
      t^2 * G.pair v v + ((∑ i, v i * (f i)^2)^2 -
        (∑ i, v i * (f i * |f i|))^2) / 8 := by
  rw [pair_sum, pair_sum, ← double_prod (fun i => v i * (f i)^2),
      ← double_prod (fun i => v i * (f i * |f i|))]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  have h := mul_nonneg (mul_nonneg (show 0 ≤ v i from hv i)
    (show 0 ≤ v j from hv j)) (scalar_square _ (f i) (f j) t (G.bit i j) ht)
  convert h using 1 <;> ring

/-- Only the linear coefficient μ + 1/8 is needed in (30). -/
theorem centered_lower {v : ι → ℝ} (hv : 0 ≤ v) (f : ι → ℝ) :
    0 ≤ G.pair (fun i => v i * f i) (fun i => v i * f i) +
      (G.pair v v + 1/8) * (∑ i, v i * (f i)^2) := by
  let V := ∑ i, v i * (f i)^2
  have hV : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg _)
  rcases hV.eq_or_lt with he | hp
  · have hz : (fun i => v i * f i) = 0 := by
      funext i
      have hi : v i * (f i)^2 ≤ V :=
        single_le_sum (f := fun j => v j * (f j)^2)
          (fun j _ => mul_nonneg (hv j) (sq_nonneg _)) (mem_univ i)
      have hh := le_antisymm (hi.trans he.ge)
        (mul_nonneg (show 0 ≤ v i from hv i) (sq_nonneg _))
      rcases mul_eq_zero.mp hh with h | h
      · simp [h]
      · have : f i = 0 := by nlinarith
        simp [this]
    change 0 ≤ G.pair (fun i => v i * f i) (fun i => v i * f i) + (G.pair v v + 1/8) * V
    rw [hz, ← he]
    simp [pair]
  · have hh := G.young_sum hv f hp.le
    refine le_of_mul_le_mul_left ?_ hp
    dsimp [V] at hh ⊢
    nlinarith only [hh, sq_nonneg (∑ i, v i * (f i * |f i|))]

def dw (v : ι → ℝ) : ι → ℝ := fun i => v i * G.degree v i

theorem pair_part (v : ι → ℝ) (i : ι) :
    G.pair (G.part v i) v = G.degree (G.dw v) i := by
  simp only [pair, part, degree, dw]
  exact sum_congr rfl fun j _ => by ring

def score (μ a h : ℝ) : ℝ :=
  a*h - (μ-1/8)*a^2 - (μ/2-1/8)*(1-2*a)

private theorem variance_identity {v : ι → ℝ} (hm : mass v = 1) (μ : ℝ) :
    (∑ i, v i * (G.degree v i - μ)^2) =
      G.pair (G.dw v) v - 2*μ*G.pair v v + μ^2 := by
  calc
    _ = G.pair (G.dw v) v - 2*μ*G.pair v v + μ^2 * mass v := by
      unfold pair dw mass
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hm, mul_one]

private theorem score_sum (v : ι → ℝ) (μ : ℝ) :
    (∑ i, v i * score μ (G.degree v i) (G.degree (G.dw v) i)) =
      G.pair (G.dw v) (G.dw v) - (μ-1/8)*G.pair (G.dw v) v -
        (μ/2-1/8)*(mass v - 2*G.pair v v) := by
  unfold pair mass
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold score dw
  ring

theorem score_average {v : ι → ℝ} (hv : 0 ≤ v) (hm : mass v = 1) :
    (3*G.pair v v - 1)^2/8 ≤
      ∑ i, v i * score (G.pair v v) (G.degree v i) (G.degree (G.dw v) i) := by
  let μ := G.pair v v
  have hh := G.centered_lower hv (fun i => G.degree v i - μ)
  have he : (fun i => v i * (G.degree v i - μ)) = G.dw v - μ • v := by
    funext i
    change v i * (G.degree v i - μ) = v i * G.degree v i - μ * v i
    ring
  rw [he, G.variance_identity hm μ, pair_sub_left, pair_sub_right, pair_sub_right,
    pair_smul_right, pair_smul_left, pair_smul_left, pair_smul_right,
    G.pair_comm v (G.dw v)] at hh
  rw [score_sum, hm]
  dsimp [μ] at hh
  nlinarith only [hh]

theorem good_site {v : ι → ℝ} (hv : 0 ≤ v) (hm : mass v = 1) :
    ∃ i, 0 ≤ score (G.pair v v) (G.degree v i) (G.degree (G.dw v) i) := by
  by_contra! hbad
  have hs : ∃ i, 0 < v i := by
    by_contra! hn
    have hh : mass v ≤ 0 := sum_nonpos fun i _ => hn i
    linarith
  obtain ⟨i, hi⟩ := hs
  have hn : (∑ j, v j * score (G.pair v v) (G.degree v j)
      (G.degree (G.dw v) j)) < ∑ _j : ι, (0 : ℝ) := by
    refine sum_lt_sum (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hv j)
      (hbad j).le) ?_
    exact ⟨i, mem_univ i, mul_neg_of_pos_of_neg hi (hbad i)⟩
  simp only [Finset.sum_const_zero] at hn
  linarith only [hn, G.score_average hv hm, sq_nonneg (3*G.pair v v - 1)]

end Erdos128Transfer.Graph
