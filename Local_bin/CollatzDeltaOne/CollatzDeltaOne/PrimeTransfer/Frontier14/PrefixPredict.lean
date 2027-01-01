import CollatzDeltaOne.PrimeTransfer.Frontier14.PrefixPool

noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open CollatzAP

/-- Predict a mark count using only integers, before calculating the orbit. -/
def predict (x n y : ℕ) := Nat.log 3 (y*2^n / x)

/-- A cheap test on the unnormalized translation. The lower test alone
is valid with no assumption on the source height or number of marks. -/
def possible (x n y k : ℕ) : Prop :=
  3^k*x ≤ y*2^n ∧ y*2^n + 2^n ≤ 3^k*x + 2^k*2^n

instance (x n y k : ℕ) : Decidable (possible x n y k) := by
  unfold possible
  infer_instance

private theorem clear_upper {a b d h : ℝ} (hd : 0 < d)
    (hu : b ≤ a/d + (h-1)) : b*d+d ≤ a+h*d := by
  have he := (le_div_iff₀ hd).mp (show b-(h-1) ≤ a/d by linarith only [hu])
  linarith only [he]

variable {x n y k : ℕ}

theorem plausible (he : orbit n x = y) : possible x n y (marks (invWord x n)) := by
  have hl := payment x n
  have hu := payment_upper x n
  rw [he, weight, invWord_length, div_mul_eq_mul_div] at hl hu
  constructor
  · have h := (div_le_iff₀ (by positivity)).mp hl
    exact_mod_cast h
  · have h := clear_upper (a := 3^(marks (invWord x n)) * (x:ℝ))
      (d := (2:ℝ)^n) (by positivity) hu
    exact_mod_cast h

theorem predict_lower (hx : 0 < x) (h : possible x n y k) : k ≤ predict x n y :=
  Nat.le_log_of_pow_le (by decide : 1 < 3) ((Nat.le_div_iff_mul_le hx).mpr h.1)

/-- The offset is at most half the source. Hence the ratio cannot
reach the next power of three. -/
theorem forced (hx : 0 < x) (hy : 2^6882 ≤ y) (hk : k ≤ 6881)
    (h : possible x n y k) : predict x n y = k := by
  have h2 : 2^k * 2 ≤ y := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hy
  have h3 := Nat.mul_le_mul_right (2^n) h2
  rw [mul_right_comm (2^k) 2] at h3
  have hu : y*2^n < 3^(k+1)*x := by
    have hh := h.2
    have hp : 0 < 3^k*x := by positivity
    rw [pow_succ, mul_right_comm (3^k) 3]
    omega
  apply le_antisymm _ (predict_lower hx h)
  by_contra! hbig
  have hp : 0 < y*2^n / x :=
    lt_of_lt_of_le (by positivity : 0 < (3:ℕ)^k) ((Nat.le_div_iff_mul_le hx).mpr h.1)
  have he : 3^(k+1) ≤ y*2^n / x :=
    (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show k+1 ≤ predict x n y from hbig)).trans
      (Nat.pow_log_le_self _ hp.ne')
  exact hu.not_ge ((Nat.le_div_iff_mul_le hx).mp he)

namespace Pool
variable (c : Pool)

/-- Only the final equality needs the orbit. The remaining comparisons
use the submitted stop, depth and source. No word occurs in the filter. -/
def prefilter (E : Finset ℕ) (u y : ℕ) : Finset ℕ :=
  (c.ids y).filter fun i =>
    let x := c.stop y i
    let n := c.depth y i
    let k := predict x n y
    32295 ≤ n ∧ n ≤ 43255+u ∧ 0 < x ∧ ¬ 3 ∣ x ∧ x % 3^2091 ∉ E ∧
    k ≤ 6881 ∧ n ∈ depths u k ∧ possible x n y k ∧ orbit n x = y

theorem prefilter_eq (E : Finset ℕ) (u : ℕ) (hy : 2^6882 ≤ y) :
    c.prefilter E u y = c.eligible E u y := by
  rw [← c.screened_eq]
  ext i
  rw [prefilter, screened, mem_filter, mem_filter]
  constructor
  · rintro ⟨hi,hl,hr,hx,hu,ho,hk,hd,_,he⟩
    have h := plausible he
    have hm : marks (c.word y i) ≤ 6881 := (predict_lower hx h).trans hk
    have hp := forced hx hy hm h
    rw [hp] at hd
    exact ⟨hi,hl,hr,hx,hu,ho,he,hm,hd⟩
  · rintro ⟨hi,hl,hr,hx,hu,ho,he,hk,hd⟩
    have h := plausible he
    have hp := forced hx hy hk h
    refine ⟨hi,hl,hr,hx,hu,ho,?_,?_,?_,he⟩
    · rw [hp]; exact hk
    · rw [hp]; exact hd
    · rw [hp]; exact h

theorem best_prefilter (E : Finset ℕ) (u : ℕ) (hy : 2^6882 ≤ y) :
    c.best E u y = optimum (c.prefilter E u y) (c.word y) := by
  rw [c.prefilter_eq E u hy, best]

end Pool

end CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
end
