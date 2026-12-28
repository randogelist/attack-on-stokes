import ShellDeriv
import ShellDiscrete

noncomputable section
namespace Peng.Critical.Shell
open Set (Ioo)
open Filter Topology
set_option maxHeartbeats 1500000

def raw (x : ℝ) :=
  let a := rt x
  let b := rt (1-x)
  (3/2)*(a^4-b^4-(a^3-b^3))/(a^2*b^2)

/-- Primitive in a form continuous at both endpoints. -/
def g (x : ℝ) :=
  let a := rt x
  let b := rt (1-x)
  (3/2)*a*b*(1/(1+b+b^2) - 1/(1+a+a^2))

theorem g_zero : g 1 = g 0 := by
  norm_num [g,rt, Real.zero_rpow]

theorem g_cont : ContinuousOn g (Set.Icc 0 1) := by
  have hr : Continuous rt := Real.continuous_rpow_const (by norm_num)
  have hs : Continuous (fun x => rt (1-x)) := hr.comp (continuous_const.sub continuous_id)
  have hp (x : ℝ) : 1 + x + x^2 ≠ 0 := by nlinarith [sq_nonneg (2*x+1)]
  unfold g
  exact (((continuous_const.mul hr).mul hs).mul
    ((continuous_const.div ((continuous_const.add hs).add (hs.pow 2)) (fun _ => hp _)).sub
     (continuous_const.div ((continuous_const.add hr).add (hr.pow 2)) (fun _ => hp _)))).continuousOn

theorem g_eq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : g x = raw x := by
  have ha := rt_pos hx.1
  have hb := rt_pos (sub_pos.mpr hx.2)
  have hsum : rt x ^ 3 + rt (1-x)^3 = 1 := by
    rw [rt_cube hx.1.le, rt_cube (sub_nonneg.mpr hx.2.le)]; ring
  dsimp only [g,raw]
  generalize rt x = a, rt (1-x) = b at ha hb hsum ⊢
  have he : a^4-b^4-(a^3-b^3) =
       a^3*b^3*(1/(1+b+b^2) - 1/(1+a+a^2)) := by
    have e1 : a-1 = -b^3/(1+a+a^2) := by
      field_simp
      linarith
    have e2 : b-1 = -a^3/(1+b+b^2) := by
      field_simp
      linarith
    rw [show a^4-b^4-(a^3-b^3)=a^3*(a-1)-b^3*(b-1) by ring, e1,e2]
    ring
  rw [he]
  field_simp

theorem g_deriv (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt g (f x) x := by
  have ha := rt_deriv hx.1
  have hb := rt_deriv' hx.2
  have ha' := rt_pos hx.1
  have hb' := rt_pos (sub_pos.mpr hx.2)
  have hn := ((((ha.pow 4).sub (hb.pow 4)).sub ((ha.pow 3).sub (hb.pow 3))).const_mul (3/2))
  have hd := (ha.pow 2).mul (hb.pow 2)
  have h := hn.div hd (by change rt x^2*rt (1-x)^2 ≠ 0; positivity)
  have hsum : rt x ^ 3 + rt (1-x)^3 = 1 := by
    rw [rt_cube hx.1.le, rt_cube (sub_nonneg.mpr hx.2.le)]; ring
  have hraw : HasDerivAt raw (f x) x := by
    convert h using 1 <;> try rfl
    norm_num [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, f]
    generalize rt x = a, rt (1-x) = b at ha' hb' hsum ⊢
    rw [show a^4+b^4-1+a^3*b^3 =
      (a^3+b^3)*(a^4+b^4)-(a^3+b^3)^2+a^3*b^3 by rw [hsum]; ring]
    field_simp
    ring
  exact hraw.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun _ ht => g_eq ht)

theorem pos_sum (c : ℕ) (hc : 2 ≤ c) :
    0 ≤ ∑ j ∈ Finset.Icc 1 (c-1), f ((j:ℝ) / c) :=
  interior_average concave g_cont g_deriv f_symm g_zero c hc

end Peng.Critical.Shell
