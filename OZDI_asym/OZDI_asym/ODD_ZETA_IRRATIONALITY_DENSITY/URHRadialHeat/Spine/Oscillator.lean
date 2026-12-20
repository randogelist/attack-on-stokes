import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-dimensional oscillator in the coordinate a = r², §100.5

The index k starts at zero, so the energy is 4(k+1). The finite sum is
the real polynomial used by GrandRHArithmeticSkeleton.laguerreOne.
The coefficient recurrence below supplies the differential equation.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

def laguerreOne (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose (k + 1) (j + 1) : ℝ) * x ^ j / (j.factorial : ℝ)

private def coef (k j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (Nat.choose (k + 1) (j + 1) : ℝ) / (j.factorial : ℝ)

private def shiftCoef (c : ℕ → ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * c (j + 1)

private def polySum (k : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), c j * x ^ j

private theorem as_polySum (k : ℕ) : laguerreOne k = polySum k (coef k) := by
  funext x
  unfold laguerreOne polySum
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coef
  ring

private theorem coeff_recurrence {k j : ℕ} (hj : j ≤ k) :
    ((j : ℝ) + 2) * shiftCoef (coef k) j + ((k : ℝ) - j) * coef k j = 0 := by
  have hb : (k + 1).choose (j + 1 + 1) * (j + 1 + 1) =
      (k + 1).choose (j + 1) * (k - j) := by
    rw [← Nat.add_one_mul_choose_eq, Nat.mul_comm, Nat.choose_mul_succ_eq,
      Nat.add_sub_add_right]
  have hb' := congrArg (fun m : ℕ => (m : ℝ)) hb
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj] at hb'
  have hs : shiftCoef (coef k) j =
      -((-1 : ℝ) ^ j * ((k + 1).choose (j + 1 + 1) : ℝ) / (j.factorial : ℝ)) := by
    have hu : (j : ℝ) + 1 ≠ 0 := by positivity
    have hv : (j.factorial : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos j) : (0 : ℝ) < _).ne'
    unfold shiftCoef coef
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hu, hv] <;> ring
  rw [hs]
  unfold coef
  calc
    _ = ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        (((k + 1).choose (j + 1) : ℝ) * ((k : ℝ) - j) -
          ((k + 1).choose (j + 1 + 1) : ℝ) * ((j : ℝ) + 1 + 1)) := by ring
    _ = 0 := by rw [hb', sub_self, mul_zero]

private theorem polySum_deriv (k : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (polySum k c)
      (∑ j ∈ Finset.range (k + 1), c j * ((j : ℝ) * x ^ (j - 1))) x :=
  HasDerivAt.fun_sum (u := Finset.range (k + 1))
    (A := fun j y => c j * y ^ j) (A' := fun j => c j * ((j : ℝ) * x ^ (j - 1)))
    (fun j _ => (hasDerivAt_pow j x).const_mul (c j))

private theorem polySum_euler (k : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    x * deriv (polySum k c) x = ∑ j ∈ Finset.range (k + 1), (j : ℝ) * c j * x ^ j := by
  rw [(polySum_deriv k c x).deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

private theorem polySum_shift (k : ℕ) (c : ℕ → ℝ) (h : c (k + 1) = 0) :
    deriv (polySum k c) = polySum k (shiftCoef c) := by
  funext x
  let d := fun j : ℕ => c j * ((j : ℝ) * x ^ (j - 1))
  have hz : d 0 = 0 := by simp [d]
  have ht : d (k + 1) = 0 := by simp [d, h]
  calc
    _ = ∑ j ∈ Finset.range (k + 1), d j := (polySum_deriv k c x).deriv
    _ = ∑ j ∈ Finset.range (k + 1 + 1), d j := by
      rw [Finset.sum_range_succ d (k + 1), ht, add_zero]
    _ = polySum k (shiftCoef c) x := by
      rw [Finset.sum_range_succ' d (k + 1), hz, add_zero]
      unfold polySum
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [d, shiftCoef, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

private theorem laguerre_shift (k : ℕ) :
    deriv (laguerreOne k) = polySum k (shiftCoef (coef k)) := by
  rw [as_polySum]
  apply polySum_shift
  simp [coef, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (k + 1))]

theorem laguerreOne_ode (k : ℕ) (a : ℝ) :
    a * deriv (deriv (laguerreOne k)) a + (2 - a) * deriv (laguerreOne k) a +
      (k : ℝ) * laguerreOne k a = 0 := by
  calc
    _ = a * deriv (polySum k (shiftCoef (coef k))) a +
        2 * polySum k (shiftCoef (coef k)) a - a * deriv (polySum k (coef k)) a +
        (k : ℝ) * polySum k (coef k) a := by
      rw [← laguerre_shift k, ← as_polySum k]
      ring
    _ = 0 := by
      rw [polySum_euler, polySum_euler]
      unfold polySum
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      calc
        _ = (((j : ℝ) + 2) * shiftCoef (coef k) j +
              ((k : ℝ) - j) * coef k j) * a ^ j := by ring
        _ = 0 := by rw [coeff_recurrence (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), zero_mul]

/-- The factor exp(-a/2) in the squared radial variable a. -/
def dressed (L : ℝ → ℝ) (a : ℝ) : ℝ := Real.exp (-a / 2) * L a

def oscillator4 (ψ : ℝ → ℝ) (a : ℝ) : ℝ :=
  -4 * a * deriv (deriv ψ) a - 8 * deriv ψ a + a * ψ a

private theorem gauss_deriv (a : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x / 2)) (Real.exp (-a / 2) * (-1 / 2)) a := by
  have h : HasDerivAt (fun x : ℝ => -x / 2) (-1 / 2) a :=
    (hasDerivAt_id' a).neg.div_const 2
  exact h.exp

/-- Conjugate the ODE by the Gaussian. Here λ = n - 1. -/
theorem oscillator_of_ode (L : ℝ → ℝ) (d a : ℝ)
    (hL : Differentiable ℝ L) (hL' : DifferentiableAt ℝ (deriv L) a)
    (h : a * deriv (deriv L) a + (2 - a) * deriv L a + d * L a = 0) :
    oscillator4 (dressed L) a = 4 * (d + 1) * dressed L a := by
  have h1 : deriv (dressed L) = fun x => Real.exp (-x / 2) * (deriv L x - L x / 2) := by
    funext x
    have hx : HasDerivAt (dressed L) (Real.exp (-x / 2) * (deriv L x - L x / 2)) x := by
      refine ((gauss_deriv x).mul (hL x).hasDerivAt).congr_deriv ?_
      ring
    exact hx.deriv
  have h2 : HasDerivAt (deriv (dressed L))
      (Real.exp (-a / 2) * (deriv (deriv L) a - deriv L a + L a / 4)) a := by
    rw [h1]
    have ha : HasDerivAt (fun x => deriv L x - L x / 2)
        (deriv (deriv L) a - deriv L a / 2) a :=
      hL'.hasDerivAt.sub ((hL a).hasDerivAt.div_const 2)
    refine ((gauss_deriv a).mul ha).congr_deriv ?_
    ring
  rw [oscillator4, h2.deriv, h1]
  calc
    _ = 4 * (d + 1) * dressed L a - 4 * Real.exp (-a / 2) *
        (a * deriv (deriv L) a + (2 - a) * deriv L a + d * L a) := by
      unfold dressed
      ring
    _ = _ := by rw [h, mul_zero, sub_zero]

/-- Energy 4n for n = k + 1, with no ODE assumption. -/
theorem oscillator_laguerre (k : ℕ) (a : ℝ) :
    oscillator4 (dressed (laguerreOne k)) a =
      4 * ((k : ℝ) + 1) * dressed (laguerreOne k) a := by
  refine oscillator_of_ode _ _ _ ?_ ?_ (laguerreOne_ode k a)
  · rw [as_polySum]
    exact fun x => (polySum_deriv k (coef k) x).differentiableAt
  · rw [laguerre_shift]
    exact (polySum_deriv k (shiftCoef (coef k)) a).differentiableAt

theorem log_shell_factor {p : ℝ} (hp : 0 < p) :
    Real.exp (-(5 * Real.log p) / 2) / Real.sqrt p = 1 / p ^ 3 := by
  have hs : Real.sqrt p = Real.exp (Real.log p / 2) := by
    rw [← Real.log_sqrt hp.le, Real.exp_log (Real.sqrt_pos.mpr hp)]
  rw [hs, ← Real.exp_sub, show -(5 * Real.log p) / 2 - Real.log p / 2 =
      -((3 : ℕ) * Real.log p) by norm_num <;> ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp, one_div]

/-- The finite signed prime row at squared radii 5 log p. The identity
holds on any set of positive integers, so it also allows ramified primes. -/
theorem finite_laguerre_pairing (k : ℕ) (s : Finset ℕ) (c : ℕ → ℝ)
    (hs : ∀ p ∈ s, 0 < p) :
    -5 * (∑ p ∈ s, c p * Real.log p / Real.sqrt p *
        dressed (laguerreOne k) (5 * Real.log p)) =
    -5 * (∑ p ∈ s, c p * Real.log p / (p : ℝ) ^ 3 *
        laguerreOne k (5 * Real.log p)) := by
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  calc
    _ = (c p * Real.log p) *
        (Real.exp (-(5 * Real.log p) / 2) / Real.sqrt p) *
        laguerreOne k (5 * Real.log p) := by
      unfold dressed
      ring
    _ = _ := by
      rw [log_shell_factor (Nat.cast_pos.mpr (hs p hp))]
      ring

#print axioms laguerreOne_ode
#print axioms oscillator_laguerre
#print axioms finite_laguerre_pairing

end Secondgen.Admission.OddURH.RadialHeat

end
