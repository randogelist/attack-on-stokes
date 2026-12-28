import ShellPolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Peng.Critical.Shell
open Set (Ioo)
open Filter Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rt (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

theorem rt_cube {x : ℝ} (hx : 0 ≤ x) : rt x ^ 3 = x := by
  unfold rt
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem rt_pos {x : ℝ} (hx : 0 < x) : 0 < rt x := Real.rpow_pos_of_pos hx _

theorem rt_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt rt (1/(3*rt x^2)) x := by
  have hh := Real.hasDerivAt_rpow_const (x := x) (p := 1/3) (Or.inl hx.ne')
  have hp := rt_pos hx
  have h : x ^ ((1:ℝ)/3 - 1) = rt x / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]; rfl
  rw [h] at hh
  have he : (1:ℝ)/3 * (rt x/x) = 1/(3*rt x^2) := by
    field_simp
    nlinarith [rt_cube hx.le]
  rwa [he] at hh

theorem rt_deriv' {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun t => rt (1-t)) (-(1/(3*rt (1-x)^2))) x := by
  have h := (rt_deriv (sub_pos.mpr hx)).comp x ((hasDerivAt_id' x).const_sub 1)
  simp only [mul_neg,mul_one] at h
  exact h

/-- The numerators of the shell function and its derivatives. -/
def f (x : ℝ) :=
  let a := rt x
  let b := rt (1-x)
  (a^4+b^4-1+a^3*b^3)/(a^5*b^5)

def f' (x : ℝ) :=
  let a := rt x
  let b := rt (1-x)
  (-5*b^7+a^3*b^4+5*a^7-b^3*a^4+5*b^3-5*a^3-2*a^3*b^6+2*a^6*b^3)/(3*a^8*b^8)

def rawBot (a b : ℝ) :=
  40*(a^6+b^6) - 50*a^3*b^3 - 10*(a^6+b^6)*a^3*b^3 + 8*a^6*b^6

def f'' (x : ℝ) :=
  let a := rt x
  let b := rt (1-x)
  (top a b - rawBot a b)/(9*a^11*b^11)

theorem first {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (f' x) x := by
  have ha := rt_deriv hx.1
  have hb := rt_deriv' hx.2
  have ha' := rt_pos hx.1
  have hb' := rt_pos (sub_pos.mpr hx.2)
  have hn := ((((ha.pow 4).add (hb.pow 4)).sub_const 1).add ((ha.pow 3).mul (hb.pow 3)))
  have hd := (ha.pow 5).mul (hb.pow 5)
  have h := hn.div hd (by change rt x^5*rt (1-x)^5 ≠ 0; positivity)
  convert h using 1 <;> try rfl
  · norm_num [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, f']
    generalize rt x = a at ha' ⊢
    generalize rt (1-x) = b at hb' ⊢
    field_simp
    ring

theorem second {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f' (f'' x) x := by
  have ha := rt_deriv hx.1
  have hb := rt_deriv' hx.2
  have ha' := rt_pos hx.1
  have hb' := rt_pos (sub_pos.mpr hx.2)
  have n1 := ((hb.pow 7).const_mul (-5)).add ((ha.pow 3).mul (hb.pow 4))
  have n2 := (n1.add ((ha.pow 7).const_mul 5)).sub ((hb.pow 3).mul (ha.pow 4))
  have n3 := (n2.add ((hb.pow 3).const_mul 5)).sub ((ha.pow 3).const_mul 5)
  have n4 := n3.sub (((ha.pow 3).const_mul 2).mul (hb.pow 6))
  have hn := n4.add (((ha.pow 6).const_mul 2).mul (hb.pow 3))
  have hd := ((ha.pow 8).const_mul 3).mul (hb.pow 8)
  have h := hn.div hd (by change 3*rt x^8*rt (1-x)^8 ≠ 0; positivity)
  convert h using 1 <;> try rfl
  · norm_num [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, f'', top, rawBot]
    generalize rt x = a at ha' ⊢
    generalize rt (1-x) = b at hb' ⊢
    field_simp
    ring

theorem f_symm (x : ℝ) : f (1-x) = f x := by
  simp only [f, sub_sub_cancel]
  ring

theorem sign_second {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : f'' x ≤ 0 := by
  have ha := rt_pos hx.1
  have hb := rt_pos (sub_pos.mpr hx.2)
  have hsum : rt x ^ 3 + rt (1-x)^3 = 1 := by
    rw [rt_cube hx.1.le, rt_cube (sub_nonneg.mpr hx.2.le)]; ring
  have eq : rawBot (rt x) (rt (1-x)) = bot (rt x) (rt (1-x)) := by
    generalize rt x = a, rt (1-x) = b at hsum ⊢
    have e : a^6+b^6 = (a^3+b^3)^2 - 2*a^3*b^3 := by ring
    unfold rawBot bot
    rw [e,hsum]
    ring
  dsimp only [f'']
  rw [eq]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (poly_bound ha hb hsum)) (by positivity)

theorem concave : ConcaveOn ℝ (Ioo 0 1) f := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Ioo 0 1)
    (fun x hx => (first hx).continuousAt.continuousWithinAt) ?_ ?_ ?_
  · exact fun _ hx => (first (interior_subset hx)).hasDerivWithinAt
  · exact fun _ hx => (second (interior_subset hx)).hasDerivWithinAt
  · exact fun _ hx => sign_second (interior_subset hx)

end Peng.Critical.Shell
