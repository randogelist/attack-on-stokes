import PengCore

/-! The scale normalization and the final finite-sum comparison. -/

noncomputable section
namespace Peng
open Finset OMA.S_arxiv_2606_27606

def scale (r : ℝ) := Real.sqrt (r*(1+r))

def demand (r : ℝ) := (1 + 1/r + 1/r^2) / (L * Real.sqrt (1 + 1/r))

def Coverage (m h W : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → demand r ≤
    edge m h r + (Real.sqrt (1/r)/r) * edge m h (1/r) + W r / scale r

def WindowBound (m W : ℝ → ℝ) (N : ℕ) (x : ℕ → ℝ) : Prop :=
  2 * (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, reward W x a b) +
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, cost m x a b) ≤ 2 * A N x * E3 N x

lemma scale_pos {r : ℝ} (hr : 0 < r) : 0 < scale r := by
  unfold scale
  positivity

lemma scale_eq {r : ℝ} (hr : 0 < r) :
    scale r = r * Real.sqrt (1+1/r) := by
  unfold scale
  rw [show r*(1+r) = r^2*(1+1/r) by field_simp; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]

lemma scale_recip {r : ℝ} (hr : 0 < r) :
    scale r * (Real.sqrt (1/r) / r) = scale (1/r) := by
  rw [scale_eq hr]
  unfold scale
  rw [Real.sqrt_mul (by positivity : 0 ≤ 1/r)]
  field_simp

lemma demand_scale {r : ℝ} (hr : 0 < r) :
    L * scale r * demand r = r + 1 + 1/r := by
  have hp := L_pos
  unfold demand
  rw [scale_eq hr]
  field_simp

lemma rescale {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℕ → ℝ) :
    x a * v x b * v x (a+b) = scale (ratio a b) * (y x a * y x b * y x (a+b)) := by
  have he : ratio a b * (1 + ratio a b) = ((b:ℝ)*(a+b)) / a^2 := by
    unfold ratio
    field_simp
  unfold scale y v
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_add]
  field_simp

lemma rescale_cubic {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℕ → ℝ) :
    cubic x a b = (ratio a b + 1 + 1/ratio a b) * (y x a * y x b * y x (a+b)) := by
  unfold cubic ratio kernel y
  rw [Nat.cast_add]
  field_simp
  ring

lemma cubic_comm (x : ℕ → ℝ) (a b : ℕ) : cubic x a b = cubic x b a := by
  unfold cubic kernel
  rw [Nat.add_comm a b]
  ring

lemma scale_coverage {m h W : ℝ → ℝ} (hc : Coverage m h W)
    {r : ℝ} (hr : 1 ≤ r) :
    r + 1 + 1/r ≤ L*(edge m h r * scale r + edge m h (1/r) * scale (1/r) + W r) := by
  have hp : 0 < r := by linarith
  have hz := scale_pos hp
  rw [← demand_scale hp]
  refine (mul_le_mul_of_nonneg_left (hc r hr) (mul_nonneg L_pos.le hz.le)).trans_eq ?_
  rw [← scale_recip hp, mul_assoc L, mul_add (scale r), mul_div_cancel₀ _ hz.ne']
  ring

lemma reward_nn {W : ℝ → ℝ} (hw : ∀ r, 0 < r → 0 ≤ W r)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 ≤ reward W x a b := by
  have hn : ∀ i, 0 ≤ y x i := fun i => mul_nonneg (Nat.cast_nonneg _) (hx i)
  exact mul_nonneg (mul_nonneg (mul_nonneg (hw _ (ratio_pos ha hb)) (hn a)) (hn b)) (hn _)

lemma compare_ordered {m h W : ℝ → ℝ} (hc : Coverage m h W)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    cubic x a b ≤ L*(charge m h x a b + charge m h x b a + reward W x a b) := by
  have hb := ha.trans hab
  have hr : 1 ≤ ratio a b := by
    apply (one_le_div (by positivity : 0 < (a:ℝ))).mpr
    exact_mod_cast hab
  have hp : 0 ≤ y x a * y x b * y x (a+b) := by
    unfold y
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx _))
      (mul_nonneg (Nat.cast_nonneg _) (hx _))) (mul_nonneg (Nat.cast_nonneg _) (hx _))
  have hr' : 1 / ratio a b = ratio b a := by
    unfold ratio
    rw [one_div, inv_div]
  have hs := scale_coverage hc hr
  rw [hr'] at hs
  rw [rescale_cubic ha hb, hr']
  refine (mul_le_mul_of_nonneg_right hs hp).trans_eq ?_
  have hcharge (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
      charge m h x i j =
      edge m h (ratio i j) * scale (ratio i j) * (y x i * y x j * y x (i+j)) := by
    unfold charge
    rw [mul_assoc (edge _ _ _) (scale _), ← rescale hi hj x]
    ring
  rw [hcharge a b ha hb, hcharge b a hb ha]
  unfold reward
  rw [Nat.add_comm b a]
  ring

lemma compare_all {m h W : ℝ → ℝ} (hc : Coverage m h W)
    (hw : ∀ r, 0 < r → 0 ≤ W r)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    cubic x a b ≤ L*((charge m h x a b + reward W x a b) +
                      (charge m h x b a + reward W x b a)) := by
  rcases le_total a b with hab|hba
  · have z := mul_nonneg L_pos.le (reward_nn hw hx hb ha)
    linarith only [compare_ordered hc hx ha hab, z]
  · have z := mul_nonneg L_pos.le (reward_nn hw hx ha hb)
    rw [cubic_comm x a b]
    linarith only [compare_ordered hc hx hb hba, z]

/-- Assemble the scalar and window estimates at the precise target constant. -/
theorem bound_of_window {m h W : ℝ → ℝ} (split : ValidSplit m h) (hc : Coverage m h W)
    (hw : ∀ r, 0 < r → 0 ≤ W r)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (integrated : WindowBound m W N x) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x := by
  let I := Icc 1 N
  let F (a b : ℕ) := charge m h x a b + reward W x a b
  have h1 : C N x ≤ L * (∑ a ∈ I, ∑ b ∈ I, (F a b + F b a)) := by
    simp only [mul_sum]
    exact sum_le_sum fun a ha => sum_le_sum fun b hb =>
      compare_all hc hw hx (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  have h2 : 2 * (∑ a ∈ I, ∑ b ∈ I, charge m h x a b) ≤
      ∑ a ∈ I, ∑ b ∈ I, cost m x a b := by
    rw [mul_sum]
    exact sum_le_sum fun a ha => shift_charge split N x hx cut (mem_Icc.mp ha).1
  have swap : (∑ a ∈ I, ∑ b ∈ I, F b a) = ∑ a ∈ I, ∑ b ∈ I, F a b := sum_comm
  simp only [sum_add_distrib, swap] at h1
  have h3 : (∑ a ∈ I, ∑ b ∈ I, F a b) + (∑ a ∈ I, ∑ b ∈ I, F a b) ≤
      2 * A N x * E3 N x := by
    simp only [F, sum_add_distrib]
    unfold WindowBound at integrated
    dsimp only [I] at h2 ⊢
    linarith only [integrated, h2]
  refine h1.trans ((mul_le_mul_of_nonneg_left h3 L_pos.le).trans_eq ?_)
  unfold L
  ring

end Peng
