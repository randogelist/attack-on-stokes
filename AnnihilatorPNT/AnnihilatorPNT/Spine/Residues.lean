import AnnihilatorPNT.Spine.Bernoulli
import AnnihilatorPNT.Spine.Staircase

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace AnnihilatorPNT

/-- Fixed-modulus progression limits for the mass function w. -/
def AP (w : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ v ∈ Finset.range d,
    Tendsto (fun x : ℝ => stair (fun n => if n % d = v then w n else 0) x / x)
      atTop (𝓝 (if v.Coprime d then 1 / (d.totient : ℝ) else 0))

def unitMean (q : ℚ) : ℝ :=
  ∑ v ∈ Finset.range q.den,
    (if v.Coprime q.den then 1 / (q.den.totient : ℝ) else 0) *
      bernoulli ((v : ℝ) * (q : ℝ))

theorem ap_pnt {w : ℕ → ℝ} (h : AP w) :
    Tendsto (fun x : ℝ => stair w x / x) atTop (𝓝 1) := by
  have he : (fun n : ℕ => if n % 1 = 0 then w n else 0) = w := by
    funext n
    exact if_pos (Nat.mod_one n)
  have h₁ := h 1 Nat.one_pos 0 (Finset.mem_range.mpr Nat.one_pos)
  rw [he] at h₁
  simpa [Nat.totient_one] using h₁

private theorem bernoulli_mod_den (n : ℕ) (q : ℚ) :
    bernoulli (((n % q.den : ℕ) : ℝ) * (q : ℝ)) = bernoulli ((n : ℝ) * (q : ℝ)) := by
  have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    rw [Rat.cast_def, mul_div_cancel₀ _ hd]
  have hn : ((n % q.den : ℕ) : ℝ) + (q.den : ℝ) * ((n / q.den : ℕ) : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  have hs : ((n % q.den : ℕ) : ℝ) * (q : ℝ) +
      ((((n / q.den : ℕ) : ℤ) * q.num : ℤ) : ℝ) = (n : ℝ) * (q : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast, ← hq]
    linear_combination (q : ℝ) * hn
  unfold bernoulli
  rw [← hs, Int.fract_add_intCast]

private theorem stair_partition (w : ℕ → ℝ) (q : ℚ) (x : ℝ) :
    (∑ v ∈ Finset.range q.den,
      stair (fun n => if n % q.den = v then w n else 0) x / x *
        bernoulli ((v : ℝ) * (q : ℝ))) =
      stair (fun n => w n * bernoulli ((n : ℝ) * (q : ℝ))) x / x := by
  simp only [stair, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [Finset.sum_eq_single_of_mem (n % q.den) (Finset.mem_range.mpr (Nat.mod_lt n q.den_pos))]
  · rw [if_pos rfl, bernoulli_mod_den, mul_right_comm]
  · intro v _ hv
    simp only [if_neg (Ne.symm hv), zero_mul]

theorem ap_bernoulli {w : ℕ → ℝ} (h : AP w) (q : ℚ) :
    Tendsto (fun x : ℝ => stair (fun n => w n * bernoulli ((n : ℝ) * (q : ℝ))) x / x)
      atTop (𝓝 (unitMean q)) := by
  simp_rw [← stair_partition w q]
  unfold unitMean
  refine tendsto_finsetSum (Finset.range q.den) ?_
  intro v hv
  exact (h q.den q.den_pos v hv).mul tendsto_const_nhds

end AnnihilatorPNT

end
