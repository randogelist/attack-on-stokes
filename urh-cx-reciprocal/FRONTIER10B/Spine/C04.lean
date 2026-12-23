import Mathlib

/-! Reflection on the imaginary axis and an exact rational support test.
The energy estimates used in the last theorem are separate inputs. -/
set_option autoImplicit false
noncomputable section
namespace FRONTIER10B.C04
open Finset
open scoped ComplexConjugate

def rate (i : ℕ) : ℝ := (i : ℝ) + 11/2
def F (S : Finset ℕ) (v : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ S, (v i : ℂ) / (z + (rate i : ℂ))
def factor (i : ℕ) (z : ℂ) : ℂ := (z - (rate i : ℂ)) / (z + (rate i : ℂ))
def J (S : Finset ℕ) (z : ℂ) : ℂ := ∏ i ∈ S, factor i z
def G (S : Finset ℕ) (v : ℕ → ℝ) (z : ℂ) : ℂ := J S z * F S v (-z)
def cost (S : Finset ℕ) : ℚ := ∏ i ∈ S, ((i : ℚ) + 8) / ((i : ℚ) + 3)

theorem unit_axis (S : Finset ℕ) (u : ℝ) : ‖J S (u * Complex.I)‖ = 1 := by
  rw [J, norm_prod]
  refine prod_eq_one fun i _ => ?_
  have h : (u : ℂ) * Complex.I - (rate i : ℂ) =
      -conj ((u : ℂ) * Complex.I + (rate i : ℂ)) := by
    simp [sub_eq_add_neg] <;> ring
  have hn : (u : ℂ) * Complex.I + (rate i : ℂ) ≠ 0 := by
    intro he
    have hp : 0 < rate i := by unfold rate; positivity
    apply hp.ne'
    simpa using congrArg Complex.re he
  rw [factor, norm_div, h, norm_neg, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hn)]

theorem reflection (S : Finset ℕ) (v : ℕ → ℝ) (u : ℝ) :
    ‖G S v (u * Complex.I)‖ = ‖F S v (u * Complex.I)‖ := by
  have hc : F S v (-(u * Complex.I)) = conj (F S v (u * Complex.I)) := by
    simp [F, map_sum, map_div₀]
  rw [G, norm_mul, unit_axis, one_mul, hc, Complex.norm_conj]

theorem cost_eq (S : Finset ℕ) : (cost S : ℝ) = ‖J S (5/2)‖⁻¹ := by
  unfold cost J
  rw [norm_prod, ← Finset.prod_inv_distrib]
  push_cast
  refine prod_congr rfl fun i _ => ?_
  have he : factor i (5/2) = (((-((i : ℝ)+3))/((i : ℝ)+8) : ℝ) : ℂ) := by
    unfold factor rate
    push_cast
    congr 1 <;> ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < (i : ℝ) + 3),
    abs_of_pos (by positivity : 0 < (i : ℝ) + 8), inv_div]

private def P (n : ℕ) : ℚ :=
  ((n : ℚ)+3) * ((n : ℚ)+4) * ((n : ℚ)+5) * ((n : ℚ)+6) * ((n : ℚ)+7)

private theorem P_pos (n : ℕ) : 0 < P n := by unfold P; positivity

private theorem step (n : ℕ) :
    (((n : ℚ)+8) / ((n : ℚ)+3)) * P n = P (n+1) := by
  unfold P
  push_cast
  field_simp
  <;> ring

private theorem telescope (L n : ℕ) :
    cost (Icc L (L+n)) * P L = P (L+n+1) := by
  induction n with
  | zero => simpa [cost] using step L
  | succ n ih =>
    have he : Icc L (L+n.succ) = insert (L+n.succ) (Icc L (L+n)) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hn : L+n.succ ∉ Icc L (L+n) := by
      rw [mem_Icc]
      omega
    rw [he, cost, prod_insert hn, mul_assoc]
    change (((↑(L+n.succ) : ℚ)+8) / ((↑(L+n.succ) : ℚ)+3)) *
      (cost (Icc L (L+n)) * P L) = _
    rw [ih]
    exact step (L+n.succ)

theorem band (L : ℕ) : cost (Icc L (2*L)) ≤ 32 := by
  rw [two_mul]
  by_contra! h
  have hlt := mul_lt_mul_of_pos_right h (P_pos L)
  rw [telescope] at hlt
  apply (not_le_of_gt hlt)
  unfold P
  push_cast
  calc
    _ ≤ (2*((L : ℚ)+3)) * (2*((L : ℚ)+4)) * (2*((L : ℚ)+5)) *
        (2*((L : ℚ)+6)) * (2*((L : ℚ)+7)) := by
      gcongr <;> linarith
    _ = _ := by ring

/-- hH, hP and hA are the separate harmonic, pole and arithmetic
estimates for the given support. hgrid is the rounding and tail bound.
The output gives the margin times the normalized squared length T. -/
theorem margin (S : Finset ℕ) (hS : cost S ≤ 40)
    (b d e B T H P₀ A K grid : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hB : 0 ≤ B) (hb : 24*d + 12*e ≤ b)
    (hH : 61/100*b*B ≤ H)
    (hP : cost S ≤ 40 → -(13/4)*e*B ≤ P₀)
    (hA : cost S ≤ 40 → A ≤ 141/10*d*B)
    (hK : K = 2*(H + P₀ - A)) (hgrid : K + 17/22*T ≤ grid) :
    17/22*T ≤ grid := by
  linarith only [hP hS, hA hS, hH, hK, hgrid, mul_le_mul_of_nonneg_right hb hB,
    mul_nonneg hd hB, mul_nonneg he hB]

end FRONTIER10B.C04
end
