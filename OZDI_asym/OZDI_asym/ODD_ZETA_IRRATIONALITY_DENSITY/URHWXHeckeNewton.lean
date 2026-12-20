import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# WX-01. A finite test for the full sequence of local traces

Represent the reciprocal local factor P inside the formal power series
ring, with a bound on its degree. For the trace sequence t the relation
P T = -X P' determines P successively from the initial traces. Once P
is known, cancellation gives every trace, with no division by a root.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01.Newton

open PowerSeries

/-- At exponent n the trace is n times the logarithmic coefficient.
The constant trace is zero even when the degree bound is positive. -/
structure Denominator (t : ℕ → ℂ) (d : ℕ) (P : PowerSeries ℂ) : Prop where
  zero : t 0 = 0
  normalized : coeff 0 P = 1
  finite : ∀ n : ℕ, d < n → coeff n P = 0
  equation : P * PowerSeries.mk t = -(X * derivative ℂ P)

def Degree (t : ℕ → ℂ) (d : ℕ) : Prop :=
  ∃ P, Denominator t d P

variable {P Q : PowerSeries ℂ} {t u : ℕ → ℂ} {d e : ℕ}

theorem slope (P : PowerSeries ℂ) (n : ℕ) :
    coeff n (-(X * derivative ℂ P)) = -((n : ℂ) * coeff n P) := by
  rw [map_neg]
  cases n with
  | zero => rw [coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

namespace Denominator

theorem coeff_eq (h : Denominator t d P) (n : ℕ) :
    coeff n (P * PowerSeries.mk t) = -((n : ℂ) * coeff n P) := by
  rw [h.equation, slope]

theorem mul (h : Denominator t d P) (k : Denominator u e Q) :
    Denominator (t + u) (d + e) (P * Q) where
  zero := by rw [Pi.add_apply, h.zero, k.zero, add_zero]
  normalized := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, h.normalized, k.normalized, mul_one]
  finite := by
    intro n hn
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have he : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    by_cases hd : d < x.1
    · rw [h.finite _ hd, zero_mul]
    · rw [k.finite x.2 (by omega), mul_zero]
  equation := by
    have hs : PowerSeries.mk (t + u) = PowerSeries.mk t + PowerSeries.mk u := by
      apply PowerSeries.ext
      intro n
      rw [map_add, coeff_mk, coeff_mk, coeff_mk, Pi.add_apply]
    calc
      _ = Q * (P * PowerSeries.mk t) + P * (Q * PowerSeries.mk u) := by rw [hs]; ring
      _ = _ := by
        rw [h.equation, k.equation, (derivative ℂ).leibniz, smul_eq_mul, smul_eq_mul]
        ring

/-- Newton's recursion needs the larger of the two degree bounds.
For the coefficient of order n, the term containing P_n drops out
of P T because the constant coefficient of T is zero. -/
theorem eq_of_initial (h : Denominator t d P) (k : Denominator u e Q)
    (he : ∀ n : ℕ, 0 < n → n ≤ max d e → t n = u n) : P = Q := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact h.normalized.trans k.normalized.symm
    by_cases hl : n ≤ max d e
    · have hp : coeff n (P * PowerSeries.mk t) = coeff n (Q * PowerSeries.mk u) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have ha : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
        rw [coeff_mk, coeff_mk]
        by_cases hx0 : x.2 = 0
        · rw [hx0, h.zero, k.zero, mul_zero, mul_zero]
        · rw [ih x.1 (by omega), he x.2 (by omega) (by omega)]
      rw [h.coeff_eq, k.coeff_eq, neg_inj] at hp
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hp
    · have hm := lt_of_not_ge hl
      rw [h.finite n ((le_max_left _ _).trans_lt hm),
        k.finite n ((le_max_right _ _).trans_lt hm)]

theorem traces_eq (h : Denominator t d P) (k : Denominator u e P) : t = u := by
  have hn : P ≠ 0 := by
    intro hp
    have h0 := h.normalized
    rw [hp, map_zero] at h0
    exact zero_ne_one h0
  have hm : PowerSeries.mk t = PowerSeries.mk u :=
    mul_left_cancel₀ hn (h.equation.trans k.equation.symm)
  funext n
  exact (coeff_mk n t).symm.trans ((congrArg (coeff n) hm).trans (coeff_mk n u))

end Denominator

namespace Degree

theorem mono (h : Degree t d) (hle : d ≤ e) : Degree t e := by
  obtain ⟨P, hp⟩ := h
  exact ⟨P, hp.zero, hp.normalized, fun n hn => hp.finite n (hle.trans_lt hn), hp.equation⟩

theorem zero : Degree 0 0 := by
  refine ⟨1, rfl, coeff_zero_one, fun n hn => ?_, ?_⟩
  · rw [coeff_one, if_neg hn.ne']
  · rw [derivative_one, mul_zero, neg_zero, one_mul]
    exact PowerSeries.ext fun n => by rw [coeff_mk, Pi.zero_apply, map_zero]

theorem add (h : Degree t d) (k : Degree u e) : Degree (t + u) (d + e) := by
  obtain ⟨P, hp⟩ := h
  obtain ⟨Q, hq⟩ := k
  exact ⟨P * Q, hp.mul hq⟩

theorem sum {ι : Type} (S : Finset ι) (t : ι → ℕ → ℂ) (d : ι → ℕ)
    (h : ∀ i ∈ S, Degree (t i) (d i)) : Degree (∑ i ∈ S, t i) (∑ i ∈ S, d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eq_of_initial (h : Degree t d) (k : Degree u e)
    (he : ∀ n : ℕ, 0 < n → n ≤ max d e → t n = u n) : t = u := by
  obtain ⟨P, hp⟩ := h
  obtain ⟨Q, hq⟩ := k
  have hPQ := hp.eq_of_initial hq he
  subst Q
  exact hp.traces_eq hq

end Degree

#print axioms Denominator.mul
#print axioms Denominator.eq_of_initial
#print axioms Degree.sum
#print axioms Degree.eq_of_initial

end Secondgen.Admission.OddURH.WX01.Newton

end
