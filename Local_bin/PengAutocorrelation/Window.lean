import Endpoint

/-! Sum the four row estimates. This stage uses only finite sums. -/
noncomputable section
namespace Peng.Cert
open Finset OMA.S_arxiv_2606_27606

def Row.Estimate (w : Row) (N : ℕ) (x : ℕ → ℝ) : Prop :=
  (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, reward w.bonus x a b) ≤
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, cost w.used x a b

theorem window_sum {N : ℕ} {x : ℕ → ℝ}
    (h1 : row1.Estimate N x) (h2 : row2.Estimate N x)
    (h3 : row3.Estimate N x) (h4 : row4.Estimate N x) :
    WindowBound m W N x := by
  have hc (a b : ℕ) :
      cost m x a b = 2*(x a * (v x b)^2) - 2*(
        cost row1.used x a b + cost row2.used x a b +
        cost row3.used x a b + cost row4.used x a b) := by
    unfold cost m
    ring
  have hb (a b : ℕ) :
      reward W x a b =
        reward row1.bonus x a b + reward row2.bonus x a b +
        reward row3.bonus x a b + reward row4.bonus x a b := by
    unfold reward W
    ring
  have he : (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, x a * (v x b)^2) = A N x * E3 N x := by
    simp only [← mul_sum, energy, ← sum_mul, A]
  unfold WindowBound
  unfold Row.Estimate at h1 h2 h3 h4
  simp only [hc, hb, sum_add_distrib, sum_sub_distrib,
    ← mul_sum  _ _ (2:ℝ), he]
  linarith only [h1,h2,h3,h4]

theorem bound_of_rows (box : CompactMargins)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (h1 : row1.Estimate N x) (h2 : row2.Estimate N x)
    (h3 : row3.Estimate N x) (h4 : row4.Estimate N x) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x :=
  bound_of_window (restricted_split box endpoint) (coverage box endpoint)
    (fun r _ => W_nn r) N x hx cut (window_sum h1 h2 h3 h4)

end Peng.Cert
