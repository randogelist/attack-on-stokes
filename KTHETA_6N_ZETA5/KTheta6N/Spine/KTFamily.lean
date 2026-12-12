import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! ## Compact determinant, positive normalization and primitive degree -/

namespace KTheta.Family

open Polynomial
open scoped BigOperators

noncomputable section

/-- Integer nodes of the reduced denominator D_(8n) / D_n. -/
def poles (n : ℕ) : Finset ℕ := Finset.Icc (n + 1) (8 * n)

def D (m : ℕ) : Polynomial ℚ :=
  ∏ a ∈ Finset.Icc 1 m, (X + C ((a : ℚ) ^ 2))

def T (n : ℕ) : Polynomial ℚ :=
  ∏ a ∈ poles n, (X + C ((a : ℚ) ^ 2))

def node (a : ℕ) : ℚ := -((a : ℚ) ^ 2)

/-- The affine pole functional has constant term poleConst and slope a^4. -/
def harmonic5 (a : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 a, 1 / (j : ℚ) ^ 5

def poleConst (a : ℕ) : ℚ :=
  -((a : ℚ) ^ 4 * harmonic5 a) + 1 / (2 * (a : ℚ)) - 1 / 4

def moment (e : ℕ) : ℚ :=
  (-1 : ℚ) ^ e * _root_.bernoulli (2 * e + 2) *
    ((2 * e + 3 : ℕ) : ℚ) * ((2 * e + 4 : ℕ) : ℚ) *
    ((2 * e + 5 : ℕ) : ℚ) / 24

def polyMoment (p : Polynomial ℚ) : ℚ := p.sum (fun e a => a * moment e)

def quotient (n k : ℕ) : Polynomial ℚ :=
  ((D n) ^ 4 * X ^ k).divByMonic (T n)

/-- The coefficient of (t+a^2)^(-1) for D_n(t)^4/T(t), at a retained pole. -/
def residue (n a : ℕ) : ℚ :=
  (D n).eval (node a) ^ 4 /
    ∏ b ∈ (poles n).erase a, (node a - node b)

def slopeMoment (n k : ℕ) : ℚ :=
  ∑ a ∈ poles n, residue n a * node a ^ k * (a : ℚ) ^ 4

def constMoment (n k : ℕ) : ℚ :=
  polyMoment (quotient n k) +
    ∑ a ∈ poles n, residue n a * node a ^ k * poleConst a

def slope (n : ℕ) : Matrix (Fin (6 * n)) (Fin (6 * n)) ℚ :=
  fun i j => slopeMoment n (i.val + j.val)

def intercept (n : ℕ) : Matrix (Fin (6 * n)) (Fin (6 * n)) ℚ :=
  fun i j => constMoment n (i.val + j.val)

def pencil (n : ℕ) : Matrix (Fin (6 * n)) (Fin (6 * n)) (Polynomial ℚ) :=
  (X : Polynomial ℚ) • (slope n).map C + (intercept n).map C

def delta (n : ℕ) : Polynomial ℚ := (pencil n).det

def scale (n : ℕ) : ℚ :=
  ((Nat.factorial (8 * n) : ℚ) ^ (12 * n) * 4 ^ (6 * n - 1)) /
    ((Nat.factorial n : ℚ) ^ (60 * n) *
      ∏ j ∈ Finset.Ico 1 (6 * n), (Nat.factorial (2 * j) : ℚ) ^ 2)

def F (n : ℕ) : Polynomial ℚ := C (scale n) * delta n

theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  apply div_pos
  · apply mul_pos
    · exact pow_pos (by exact_mod_cast Nat.factorial_pos (8 * n)) _
    · positivity
  · apply mul_pos
    · exact pow_pos (by exact_mod_cast Nat.factorial_pos n) _
    · exact Finset.prod_pos (fun j _ => pow_pos (by exact_mod_cast Nat.factorial_pos (2 * j)) _)

theorem delta_natDegree_le (n : ℕ) : (delta n).natDegree ≤ 6 * n := by
  simpa [delta, pencil] using
    (Polynomial.natDegree_det_X_add_C_le (slope n) (intercept n))

theorem F_natDegree_le (n : ℕ) : (F n).natDegree ≤ 6 * n := by
  calc
    (F n).natDegree ≤ (C (scale n)).natDegree + (delta n).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ 6 * n := by simpa using delta_natDegree_le n

/-- This denominator is positive. Its overcounting cancels exactly in the
primitive part and rational content below. -/
def commonDen (p : Polynomial ℚ) : ℕ :=
  ∏ i ∈ p.support, (p.coeff i).den

private def otherDen (p : Polynomial ℚ) (k : ℕ) : ℕ :=
  ∏ i ∈ p.support.erase k, (p.coeff i).den

def intCarrier (p : Polynomial ℚ) : Polynomial ℤ :=
  ∑ i ∈ p.support, Polynomial.monomial i ((p.coeff i).num * (otherDen p i : ℤ))

theorem commonDen_pos (p : Polynomial ℚ) : 0 < commonDen p := by
  exact Finset.prod_pos (fun i _ => (p.coeff i).pos)

private theorem intCarrier_coeff (p : Polynomial ℚ) (i : ℕ) :
    (intCarrier p).coeff i =
      if i ∈ p.support then (p.coeff i).num * (otherDen p i : ℤ) else 0 := by
  classical
  simp [intCarrier, Polynomial.coeff_monomial]

private theorem rat_num_eq (q : ℚ) : (q.num : ℚ) = q * (q.den : ℚ) := by
  exact (Rat.mul_den_eq_num q).symm

theorem map_intCarrier (p : Polynomial ℚ) :
    (intCarrier p).map (algebraMap ℤ ℚ) = C (commonDen p : ℚ) * p := by
  classical
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, intCarrier_coeff]
  by_cases hi : i ∈ p.support
  · rw [if_pos hi]
    have he : (p.coeff i).den * otherDen p i = commonDen p :=
      Finset.mul_prod_erase p.support (fun j => (p.coeff j).den) hi
    have heQ : ((p.coeff i).den : ℚ) * (otherDen p i : ℚ) = (commonDen p : ℚ) := by
      exact_mod_cast he
    change (((p.coeff i).num * (otherDen p i : ℤ) : ℤ) : ℚ) =
      (commonDen p : ℚ) * p.coeff i
    push_cast
    rw [rat_num_eq, ← heQ]
    ring
  · have hz : p.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
    simp [hi, hz]

/-- Positive-rational content for a nonzero polynomial; zero at the zero polynomial. -/
def ratContent (p : Polynomial ℚ) : ℚ :=
  ((intCarrier p).content : ℚ) / (commonDen p : ℚ)

/-- The primitive representative with the sign inherited from p. Mathlib
uses 1 as the primitive part at the zero polynomial. -/
def primitive (p : Polynomial ℚ) : Polynomial ℤ := (intCarrier p).primPart

theorem primitive_isPrimitive (p : Polynomial ℚ) : (primitive p).IsPrimitive :=
  Polynomial.isPrimitive_primPart _

theorem ratContent_pos (p : Polynomial ℚ) (hp : p ≠ 0) : 0 < ratContent p := by
  have hd : (commonDen p : ℚ) ≠ 0 := by exact_mod_cast (commonDen_pos p).ne'
  have hc : intCarrier p ≠ 0 := by
    intro hz
    apply hp
    have hprod : C (commonDen p : ℚ) * p = 0 := by
      simpa [hz] using (map_intCarrier p).symm
    exact (mul_eq_zero.mp hprod).resolve_left (by simpa using hd)
  have hnonneg : 0 ≤ (intCarrier p).content :=
    Int.nonneg_of_normalize_eq_self Polynomial.normalize_content
  have hpos : 0 < (intCarrier p).content :=
    lt_of_le_of_ne hnonneg (Ne.symm (mt Polynomial.content_eq_zero_iff.mp hc))
  exact div_pos (by exact_mod_cast hpos) (by exact_mod_cast commonDen_pos p)

theorem factor_primitive (p : Polynomial ℚ) :
    p = C (ratContent p) * (primitive p).map (algebraMap ℤ ℚ) := by
  have hd : (commonDen p : ℚ) ≠ 0 := by exact_mod_cast (commonDen_pos p).ne'
  have hm : C (commonDen p : ℚ) * p =
      C ((intCarrier p).content : ℚ) * (primitive p).map (algebraMap ℤ ℚ) := by
    calc
      _ = (intCarrier p).map (algebraMap ℤ ℚ) := (map_intCarrier p).symm
      _ = (C (intCarrier p).content * (intCarrier p).primPart).map (algebraMap ℤ ℚ) :=
        congrArg (fun q : Polynomial ℤ => q.map (algebraMap ℤ ℚ))
          (Polynomial.eq_C_content_mul_primPart _)
      _ = _ := by simp [primitive]
  calc
    p = C ((commonDen p : ℚ)⁻¹) * (C (commonDen p : ℚ) * p) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    _ = _ := by
      rw [hm, ← mul_assoc, ← map_mul]
      simp [ratContent, div_eq_mul_inv, mul_comm]

theorem primitive_natDegree_le (p : Polynomial ℚ) :
    (primitive p).natDegree ≤ p.natDegree := by
  classical
  rw [primitive, Polynomial.natDegree_primPart]
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hnot : k ∉ p.support := by
    simpa [Polynomial.mem_support_iff] using
      (Polynomial.coeff_eq_zero_of_natDegree_lt hk : p.coeff k = 0)
  simp [intCarrier_coeff, hnot]

def P (n : ℕ) : Polynomial ℤ := primitive (F n)
def contentQ (n : ℕ) : ℚ := ratContent (F n)

theorem P_isPrimitive (n : ℕ) : (P n).IsPrimitive := primitive_isPrimitive _

theorem P_natDegree_le (n : ℕ) : (P n).natDegree ≤ 6 * n :=
  (primitive_natDegree_le (F n)).trans (F_natDegree_le n)

theorem contentQ_pos (n : ℕ) (hn : F n ≠ 0) : 0 < contentQ n :=
  ratContent_pos _ hn

theorem F_factor (n : ℕ) :
    F n = C (contentQ n) * (P n).map (algebraMap ℤ ℚ) := factor_primitive _

theorem eval_F_eq (n : ℕ) (x : ℝ) :
    (F n).eval₂ (algebraMap ℚ ℝ) x =
      (contentQ n : ℝ) * (P n).eval₂ (algebraMap ℤ ℝ) x := by
  have ht : (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ :=
    Subsingleton.elim _ _
  conv_lhs => rw [F_factor n]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, ht] <;> rfl

theorem eval_F_eq_scale (n : ℕ) (x : ℝ) :
    (F n).eval₂ (algebraMap ℚ ℝ) x =
      (scale n : ℝ) * (delta n).eval₂ (algebraMap ℚ ℝ) x := by
  simp only [F, Polynomial.eval₂_mul, Polynomial.eval₂_C] <;> rfl

theorem P_eval_pos (n : ℕ) (x : ℝ)
    (hp : 0 < (F n).eval₂ (algebraMap ℚ ℝ) x) :
    0 < (P n).eval₂ (algebraMap ℤ ℝ) x := by
  have hn : F n ≠ 0 := by
    intro hz
    simpa [hz] using hp
  have hc : 0 < (contentQ n : ℝ) := by exact_mod_cast contentQ_pos n hn
  rw [eval_F_eq] at hp
  exact (mul_pos_iff_of_pos_left hc).mp hp

end

end KTheta.Family
