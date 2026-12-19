import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# WX-03. The local calculation for a cyclic extension

For a character of order m, the j-th power is unramified at a prime
of inertia order e exactly when e divides j. The Frobenius value of
the e-th power has order r, the residue degree. The arithmetic
identification of these data is separate from the product calculation.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open Finset

/-- One complete period of the Frobenius values, evaluated at T. -/
theorem period_product {r : ℕ} {ζ : ℂ} (hr : 0 < r)
    (hζ : IsPrimitiveRoot ζ r) (T : ℂ) :
    (∏ j ∈ range r, (1 - ζ ^ j * T)⁻¹) = (1 - T ^ r)⁻¹ := by
  have hp := X_pow_sub_C_eq_prod hζ hr (show T ^ r = T ^ r from rfl)
  have he := congrArg (Polynomial.eval (1 : ℂ)) hp
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_prod, one_pow] at he
  rw [Finset.prod_inv_distrib, he]

/-- Every Frobenius value occurs once per prime above the base prime. -/
theorem periods_product {r : ℕ} {ζ : ℂ} (hr : 0 < r)
    (hζ : IsPrimitiveRoot ζ r) (T : ℂ) (g : ℕ) :
    (∏ j ∈ range (r * g), (1 - ζ ^ j * T)⁻¹) = ((1 - T ^ r)⁻¹) ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hshift : ζ ^ (r * g) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ ((1 - T ^ r)⁻¹) g]
    simp only [pow_add, hshift, one_mul, period_product hr hζ T]

/-- The j-th power uses its own conductor. In particular slot zero
contributes a factor even at a totally ramified prime. -/
def powerFactor (e : ℕ) (ζ T : ℂ) (j : ℕ) : ℂ :=
  if e ∣ j then (1 - ζ ^ (j / e) * T)⁻¹ else 1

/-- Reindex the surviving powers by the multiples of e. -/
theorem unramified_product {e : ℕ} (he : 0 < e) (ζ T : ℂ) (n : ℕ) :
    (∏ j ∈ range (e * n), powerFactor e ζ T j) =
      ∏ i ∈ range n, (1 - ζ ^ i * T)⁻¹ := by
  symm
  refine Finset.prod_of_injOn (fun i : ℕ => e * i) ?_ ?_ ?_ ?_
  · intro i _ j _ hij
    exact Nat.mul_left_cancel he hij
  · intro i hi
    exact mem_range.mpr ((mul_lt_mul_iff_right₀ he).mpr (mem_range.mp hi))
  · intro j hj hout
    have hnd : ¬ e ∣ j := by
      rintro ⟨i, rfl⟩
      have hi : i < n := (mul_lt_mul_iff_right₀ he).mp (mem_range.mp hj)
      exact hout ⟨i, mem_range.mpr hi, rfl⟩
    simp only [powerFactor, if_neg hnd]
  · intro i _
    rw [powerFactor, if_pos (dvd_mul_right e i), Nat.mul_div_cancel_left i he]

/-- q is the base norm, e the inertia order, r the residue degree and
g the number of primes above this one. -/
structure CyclicPrime (m : ℕ) where
  q : ℕ
  norm_gt_one : 1 < q
  e : ℕ
  r : ℕ
  g : ℕ
  inertia_pos : 0 < e
  degree_pos : 0 < r
  size_eq : m = e * (r * g)
  root : ℂ
  primitive : IsPrimitiveRoot root r

namespace CyclicPrime

variable {m : ℕ} (v : CyclicPrime m)

def hecke (j : Fin m) (s : ℂ) : ℂ :=
  powerFactor v.e v.root ((v.q : ℂ) ^ (-s)) j.val

def dedekind (s : ℂ) : ℂ :=
  ((1 - ((v.q : ℂ) ^ (-s)) ^ v.r)⁻¹) ^ v.g

theorem product (s : ℂ) : (∏ j : Fin m, v.hecke j s) = v.dedekind s := by
  unfold hecke dedekind
  rw [Fin.prod_univ_eq_prod_range (powerFactor v.e v.root ((v.q : ℂ) ^ (-s))) m]
  exact (congrArg (fun n => ∏ i ∈ range n, powerFactor v.e v.root ((v.q : ℂ) ^ (-s)) i)
    v.size_eq).trans ((unramified_product v.inertia_pos _ _ _).trans
      (periods_product v.degree_pos v.primitive _ _))

end CyclicPrime

/-- Compare two independently supplied Euler products at a single point.
No equality between their limits is assumed. -/
theorem euler_at {m : ℕ} {V : Type} (v : V → CyclicPrime m) (s : ℂ)
    {A : Fin m → ℂ} {Z : ℂ}
    (hA : ∀ j, HasProd (fun p => (v p).hecke j s) (A j))
    (hZ : HasProd (fun p => (v p).dedekind s) Z) :
    Z = ∏ j, A j := by
  have hp : HasProd (fun p => ∏ j : Fin m, (v p).hecke j s) (∏ j, A j) :=
    hasProd_prod (f := fun j p => (v p).hecke j s) (a := A) (s := univ)
      (fun j _ => hA j)
  have hid : (fun p => ∏ j : Fin m, (v p).hecke j s) =
      (fun p => (v p).dedekind s) := funext fun p => (v p).product s
  rw [hid] at hp
  exact hZ.unique hp

end Secondgen.Admission.OddURH.WX03

end
