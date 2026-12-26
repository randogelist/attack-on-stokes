import LihWang.Spine.Chord
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite coefficient arguments for the three cutoffs. The coefficients
here are unnormalized. The second derivative is evaluated algebraically. -/
noncomputable section
namespace LihWang
open Finset

def Geometric (a : ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ j : ℕ, |a (j + 3)| ≤ (13/40 : ℝ) * a 2 * q ^ (j + 1)

def bracket (a : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a 2 + ∑ j ∈ range (n+1), w (j+1) t * a (j+3)

def formalD2 (a : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  2 * a 2 + ∑ j ∈ range (n+1),
    (((j : ℝ) + 3) * ((j : ℝ) + 2)) * t^(j+1) * a (j+3)

private theorem loss {u b v c : ℝ} (hu : |u| ≤ v) (hb : |b| ≤ c) :
    -(u * b) ≤ v * c := by
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hu hb (abs_nonneg _) ((abs_nonneg _).trans hu)

private theorem totalLoss {m : ℕ} {u z : ℕ → ℝ} {c b : ℝ}
    (hc : 0 ≤ c) (hb : (∑ j ∈ range m, z j) ≤ b)
    (h : ∀ j, -(u j) ≤ c * z j) :
    -(∑ j ∈ range m, u j) ≤ c * b := by
  rw [← sum_neg_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hc)
  rw [mul_sum]
  exact sum_le_sum (fun j _ => h j)

theorem bracket_full {a : ℕ → ℝ} {q t : ℝ} (n : ℕ)
    (ha : 0 ≤ a 2) (hg : Geometric a q) (hq : 0 ≤ q) (hl : q < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    a 2 - (13/40 : ℝ) * a 2 * (1 / (1-q)^2 - 1) ≤ bracket a n t := by
  have he := totalLoss (u := fun j => w (j+1) t * a (j+3))
    (show 0 ≤ (13/40 : ℝ) * a 2 by positivity) (linearTail (n+1) hq hl) (by
      intro j
      have hw : |w (j+1) t| ≤ (j : ℝ) + 2 := by
        rw [abs_of_nonneg (w_nonneg _ ht)]
        have hh := w_linear (j+1) ht ht'
        push_cast at hh
        linarith
      exact (loss hw (hg j)).trans_eq (by ring))
  unfold bracket
  linarith only [he]

theorem bracket_half {a : ℕ → ℝ} {t : ℝ} (n : ℕ) (ha : 0 ≤ a 2)
    (hg : Geometric a (2/3)) (hc : -4 * a 2 ≤ 186 * a 3)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    a 2 / 10 ≤ bracket a n t := by
  have he := totalLoss (u := fun j => w (j+2) t * a (j+4))
    (show 0 ≤ (13/20 : ℝ) * a 2 by positivity)
    (geoTail n (q := 2/3) (by norm_num) (by norm_num)) (by
      intro j
      have hw : |w (j+2) t| ≤ 2 := by
        rw [abs_of_nonneg (w_nonneg _ ht)]
        exact w_half _ ht ht'
      exact (loss hw (hg (j+1))).trans_eq (by ring))
  have hc' : -(a 2 / 31) ≤ (1+t) * a 3 := by
    have hu := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+t by positivity)
    nlinarith only [hu, mul_le_mul_of_nonneg_right ht' ha]
  unfold bracket
  rw [sum_range_succ']
  change a 2 / 10 ≤ a 2 +
    ((∑ j ∈ range n, w (j+2) t * a (j+4)) + w 1 t * a 3)
  rw [w_one]
  norm_num at he
  linarith only [ha, he, hc']

theorem curvature_bound {a : ℕ → ℝ} {t : ℝ} (n : ℕ) (ha : 0 ≤ a 2)
    (hg : Geometric a (15/64)) (ht : |t| ≤ 1) :
    (6/5 : ℝ) * a 2 ≤ formalD2 a n t := by
  have he := totalLoss
    (u := fun j => (((j : ℝ)+3)*((j : ℝ)+2)) * t^(j+1) * a (j+3))
    (show 0 ≤ (13/40 : ℝ) * a 2 by positivity)
    (curveTail (n+1) (q := 15/64) (by norm_num) (by norm_num)) (by
      intro j
      have hw : |(((j : ℝ)+3)*((j : ℝ)+2)) * t^(j+1)| ≤
          ((j : ℝ)+3)*((j : ℝ)+2) := by
        rw [abs_mul, abs_pow, abs_of_nonneg
          (show (0 : ℝ) ≤ ((j : ℝ)+3)*((j : ℝ)+2) by positivity)]
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (abs_nonneg t) ht)
      exact (loss hw (hg j)).trans_eq (by ring))
  unfold formalD2
  norm_num at he
  linarith only [ha, he]

end LihWang
end
