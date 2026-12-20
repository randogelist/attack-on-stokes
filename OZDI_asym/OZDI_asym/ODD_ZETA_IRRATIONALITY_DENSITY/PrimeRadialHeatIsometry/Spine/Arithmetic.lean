import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Oscillator
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.Moments

/-!
# Prime shells and exact derivatives

The exponential sum is finite. We differentiate the whole function at
each step, then evaluate at three. The heat normalization uses the same
logarithmic shell factor as the radial oscillator.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

def radius (p : Nat.Primes) : ℝ := 5 * Real.log (p.val : ℝ)

def amplitude (p : Nat.Primes) : ℝ :=
  Real.log (p.val : ℝ) / Real.sqrt (p.val : ℝ)

def weight (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ) / (p.val : ℝ) ^ 3

def node (p : Nat.Primes) : ℝ := -(radius p / 2)

private theorem prime_cast_pos (p : Nat.Primes) : (0 : ℝ) < p.val :=
  Nat.cast_pos.mpr p.property.pos

private theorem prime_log_pos (p : Nat.Primes) : 0 < Real.log (p.val : ℝ) :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

theorem radius_nonneg (p : Nat.Primes) : 0 ≤ radius p :=
  (mul_pos (by norm_num : (0 : ℝ) < 5) (prime_log_pos p)).le

theorem weight_pos (p : Nat.Primes) : 0 < weight p :=
  div_pos (prime_log_pos p) (pow_pos (prime_cast_pos p) 3)

theorem node_injective : Function.Injective node := by
  intro p q hpq
  have hl : Real.log (p.val : ℝ) = Real.log (q.val : ℝ) := by
    unfold node radius at hpq
    linarith
  have he := congrArg Real.exp hl
  rw [Real.exp_log (prime_cast_pos p), Real.exp_log (prime_cast_pos q)] at he
  apply Subtype.ext
  exact_mod_cast he

theorem amplitude_decay (p : Nat.Primes) :
    amplitude p * Real.exp (-(radius p / 2)) = weight p := by
  calc
    _ = Real.log (p.val : ℝ) *
        (Real.exp (-(5 * Real.log (p.val : ℝ)) / 2) / Real.sqrt (p.val : ℝ)) := by
      unfold amplitude radius
      rw [neg_div]
      ring
    _ = _ := by
      rw [Secondgen.Admission.OddURH.RadialHeat.log_shell_factor (prime_cast_pos p)]
      unfold weight
      ring

variable {d : ℕ}

def primeMoment (p : Fin d → Nat.Primes) (c : Fin d → ℂ) : ℕ → ℂ :=
  moment (weight ∘ p) (node ∘ p) c

def primeDirichlet (p : Fin d → Nat.Primes) (c : Fin d → ℂ) (s : ℂ) : ℂ :=
  ∑ i, c i * (Real.log ((p i).val : ℝ) : ℂ) *
    Complex.exp (-s * (Real.log ((p i).val : ℝ) : ℂ))

private def jetTerm (p : Nat.Primes) (z : ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  z * (Real.log (p.val : ℝ) : ℂ) * (-(Real.log (p.val : ℝ) : ℂ)) ^ n *
    Complex.exp (-s * (Real.log (p.val : ℝ) : ℂ))

private theorem jet_step (p : Nat.Primes) (z : ℂ) (n : ℕ) (s : ℂ) :
    HasDerivAt (jetTerm p z n) (jetTerm p z (n + 1) s) s := by
  have hneg : HasDerivAt (fun u : ℂ => -u) (-1) s := (hasDerivAt_id' s).neg
  have h := ((hneg.mul_const
    (Real.log (p.val : ℝ) : ℂ)).cexp).const_mul
    (z * (Real.log (p.val : ℝ) : ℂ) * (-(Real.log (p.val : ℝ) : ℂ)) ^ n)
  refine h.congr_deriv ?_
  unfold jetTerm
  simp only [pow_succ]
  ring

private theorem dirichlet_jet (p : Fin d → Nat.Primes) (c : Fin d → ℂ) (n : ℕ) :
    iteratedDeriv n (primeDirichlet p c) =
      fun s => ∑ i, jetTerm (p i) (c i) n s := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext s
    simp only [primeDirichlet, jetTerm, pow_zero, mul_one]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i => jetTerm (p i) (c i) n)
      (A' := fun i => jetTerm (p i) (c i) (n + 1) s)
      (fun i _ => jet_step (p i) (c i) n s)).deriv

private theorem weight_at_three (p : Nat.Primes) :
    (weight p : ℂ) = (Real.log (p.val : ℝ) : ℂ) *
      Complex.exp (-(3 : ℂ) * (Real.log (p.val : ℝ) : ℂ)) := by
  have hr : weight p = Real.log (p.val : ℝ) *
      Real.exp (-(3 : ℝ) * Real.log (p.val : ℝ)) := by
    rw [weight, show -(3 : ℝ) * Real.log (p.val : ℝ) =
        -((3 : ℕ) * Real.log (p.val : ℝ)) by norm_num,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (prime_cast_pos p), div_eq_mul_inv]
  rw [hr, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat]

private theorem node_cast (p : Nat.Primes) :
    (node p : ℂ) = (5 / 2 : ℂ) * (-(Real.log (p.val : ℝ) : ℂ)) := by
  unfold node radius
  push_cast
  ring

/-- Every moment is a scaled complex derivative of the same finite sum. -/
theorem moment_deriv (p : Fin d → Nat.Primes) (c : Fin d → ℂ) (n : ℕ) :
    primeMoment p c n = (5 / 2 : ℂ) ^ n * iteratedDeriv n (primeDirichlet p c) 3 := by
  rw [dirichlet_jet]
  simp only [primeMoment, moment, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight_at_three, node_cast, mul_pow]
  unfold jetTerm
  ring

end PrimeRadialHeatIsometry

end
