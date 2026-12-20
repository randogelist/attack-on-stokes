import FRONTIER_PRIME.UniformChebotarev.LocalField
import FRONTIER_PRIME.AxisUnit.Linear
import FRONTIER_PRIME.AxisUnit.Ramp

noncomputable section
namespace FrontierPrime.AU
set_option autoImplicit false

def weight (m n q : ℕ) : ℝ :=
  if q.Prime then (UC.primesAbove m n q : ℝ) * (UC.inertiaDegree m n q : ℝ) *
    Real.log (q : ℝ) else 0

def normPower (m n : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1 ^ (UC.inertiaDegree m n p.1 * (p.2+1))

def primeProfile (m n : ℕ) (p : ℕ × ℕ) (t : ℝ) : ℝ :=
  weight m n p.1 * ramp (normPower m n p) t

theorem weight_nonneg (m n q : ℕ) : 0 ≤ weight m n q := by
  by_cases h : q.Prime
  · rw [weight, if_pos h]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q from h.pos)))
  · rw [weight, if_neg h]

theorem normPower_ge {m n q : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hq : q.Prime) (l : ℕ) :
    q ≤ normPower m n (q,l) := by
  have hf := (UC.local_facts hm hn hq).1
  have he : 1 ≤ UC.inertiaDegree m n q * (l+1) := Nat.mul_pos hf (Nat.succ_pos l)
  exact (pow_one q).symm.le.trans (pow_le_pow_right₀ hq.pos he)

end FrontierPrime.AU
end
