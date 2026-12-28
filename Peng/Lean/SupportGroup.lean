import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Directed group inequality for Peng's problem.
The scalar polynomial splits into two cones with positive coefficients.
No numerical grid or external inequality is needed.
-/
noncomputable section
namespace Peng.Support
open Finset

namespace Group

/-- Homogeneous polynomial after squaring the one-step inequality and
taking out a factor equal to the increase in Euclidean norm. -/
def poly (s u : ℝ) :=
  (s + u) * (111*s^2 - 91*u^2)^2 * 1000^2 -
  (535*111)^2 * (s-u) * (s^2+s*u+u^2)^2

/-- Cone with 8s ≤ 9u. -/
theorem first_cone (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ poly (x + 9*y) (x + 8*y) := by
  unfold poly
  ring_nf
  positivity

/-- Cone with 9u ≤ 8s. -/
theorem second_cone (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ poly (9*x + y) (8*x) := by
  unfold poly
  ring_nf
  positivity

theorem poly_nonneg {s u : ℝ} (hu : 0 ≤ u) (hs : u ≤ s) : 0 ≤ poly s u := by
  rcases le_total (8*s) (9*u) with h|h
  · have hh := first_cone (9*u-8*s) (s-u) (sub_nonneg.mpr h) (sub_nonneg.mpr hs)
    rwa [show 9*u-8*s+9*(s-u) = s by ring, show 9*u-8*s+8*(s-u) = u by ring] at hh
  · have hh := second_cone (u/8) (s-9*u/8) (by positivity) (by linarith)
    rwa [show 9*(u/8)+(s-9*u/8) = s by ring,show 8*(u/8)=u by ring] at hh

theorem step {s u y : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hy : 0 ≤ y)
    (h : s^2 = u^2 + y^2) :
    535/1000 * (s^3-u^3) ≤ y^3 + 20/111 * u^2*y := by
  have he : u ≤ s := le_of_sq_le_sq (by nlinarith [sq_nonneg y]) hs
  have hp := poly_nonneg hu he
  unfold poly at hp
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ (s^2-u^2) * (s^2-91/111*u^2)^2 := by
      linear_combination ((s-u)/(111^2*1000^2))*hp
    _ = _ := by rw [h];ring

end Group

/-- Appending the largest member counts precisely the terms directed to it. -/
theorem directed_insert (B : Finset ℕ) (z : ℕ → ℝ) (i : ℕ) (hi : ∀ b ∈ B, b < i) :
    (∑ b ∈ insert i B, ∑ d ∈ insert i B, if b < d then z b ^ 2 * z d else 0) =
    (∑ b ∈ B, ∑ d ∈ B, if b < d then z b ^ 2 * z d else 0) +
      (∑ b ∈ B, z b ^ 2) * z i := by
  have hn : i ∉ B := fun h => lt_irrefl _ (hi i h)
  have he : (∑ d ∈ insert i B, if i < d then z i ^ 2 * z d else 0) = 0 := by
    refine sum_eq_zero fun d hd => if_neg ?_
    rcases mem_insert.mp hd with h|h
    · exact h ▸ lt_irrefl _
    · exact not_lt.mpr (hi d h).le
  rw [sum_insert hn,he,zero_add,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_insert hn,if_pos (hi b hb),add_comm]

/-- The coefficient 0.535 holds for any finite set of positive or zero values. -/
theorem group_ineq (B : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i) :
    535/1000 * Real.sqrt (∑ b ∈ B, z b ^ 2) ^ 3 ≤
      (∑ b ∈ B, z b ^ 3) + (20/111) * (∑ b ∈ B, ∑ d ∈ B, if b < d then z b ^ 2*z d else 0) := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert i B hi ih =>
    have hn : i ∉ B := fun h => lt_irrefl _ (hi i h)
    have hV : 0 ≤ ∑ b ∈ B, z b ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h' := Real.sq_sqrt hV
    have hh := Group.step (Real.sqrt_nonneg (z i ^ 2 + ∑ b ∈ B, z b ^ 2))
      (Real.sqrt_nonneg (∑ b ∈ B, z b ^ 2)) (hz i)
      (by rw [Real.sq_sqrt (by positivity),h',add_comm])
    rw [h'] at hh
    rw [directed_insert B z i hi,sum_insert hn,sum_insert hn]
    linarith only [ih,hh]

/-- Young's product estimate in the normalization of the group charge. -/
theorem group_product (g q t v : ℝ) (hg : 0 ≤ g) (hq : 0 < q)
    (ht : 0 ≤ t) (hv : 0 ≤ v) :
    3*g*t*v^2 ≤ 4*g^3/((535/1000:ℝ)^2*q^2)*t^3 + q*(535/1000*v^3) := by
  have hh : 0 ≤ (2*g*t - 535/1000*q*v)^2 * (g*t + 535/1000*q*v) := by positivity
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (535/1000:ℝ)^2*q^2)).mp
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) hh

theorem group_cost (B : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i)
    (g q t : ℝ) (hg : 0 ≤ g) (hq : 0 < q) (ht : 0 ≤ t) :
    3*g*t*(∑ b ∈ B, z b ^ 2) ≤ 4*g^3/((535/1000:ℝ)^2*q^2)*t^3 +
      q*((∑ b ∈ B, z b ^ 3)+(20/111)*(∑ b ∈ B, ∑ d ∈ B, if b < d then z b ^ 2*z d else 0)) := by
  have h := group_product g q t (Real.sqrt (∑ b ∈ B, z b ^ 2)) hg hq ht (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (group_ineq B z hz) hq.le))

end Peng.Support
