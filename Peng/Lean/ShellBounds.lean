import Shell
import Accounts
import Row

noncomputable section
namespace Peng.Critical
open Finset
open Set (Ioo)
set_option maxHeartbeats 1300000
namespace Shell

/-- Concavity gives the reverse trapezoid estimate on each interior cell. -/
theorem trapezoid {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    (b-a) * (f a + f b) ≤ 2 * (g b - g a) := by
  let D (t : ℝ) := 2*(b-a)*g t + (b-t)^2*f a - (t-a)^2*f b
  let D' (t : ℝ) := 2*(b-a)*f t - 2*(b-t)*f a - 2*(t-a)*f b
  have hc : ContinuousOn D (Set.Icc a b) := by
    have hg : ContinuousOn g (Set.Icc a b) :=
      g_cont.mono (Set.Icc_subset_Icc ha.le hb.le)
    exact ((continuousOn_const.mul hg).add
      (((continuous_const.sub continuous_id).pow 2).mul continuous_const).continuousOn).sub
      (((continuous_id.sub continuous_const).pow 2).mul continuous_const).continuousOn
  have hm : MonotoneOn D (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := D') (convex_Icc a b) hc
    · rw [interior_Icc]
      intro t ht
      have h := g_deriv t ⟨ha.trans ht.1,ht.2.trans hb⟩
      have h1 := (((hasDerivAt_id' t).const_sub b).pow 2).mul_const (f a)
      have h2 := (((hasDerivAt_id' t).sub_const a).pow 2).mul_const (f b)
      apply HasDerivAt.hasDerivWithinAt
      convert (((h.const_mul (2*(b-a))).add h1).sub h2) using 1 <;> try rfl
      norm_num [D']
      ring
    · rw [interior_Icc]
      intro t ht
      have hpos := sub_pos.mpr hab
      have h := concave.2 (show a ∈ Ioo (0:ℝ) 1 from ⟨ha,hab.trans hb⟩)
        (show b ∈ Ioo (0:ℝ) 1 from ⟨ha.trans hab,hb⟩)
        (div_nonneg (sub_nonneg.mpr ht.2.le) hpos.le)
        (div_nonneg (sub_nonneg.mpr ht.1.le) hpos.le) (by field_simp; ring)
      simp only [smul_eq_mul] at h
      rw [show (b-t)/(b-a)*a+(t-a)/(b-a)*b=t by field_simp; ring] at h
      field_simp at h
      dsimp [D']
      linarith
  have hz := hm (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab.le
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  dsimp [D] at hz
  linarith

theorem g_symm (x : ℝ) : g (1-x) = -g x := by
  simp only [g, sub_sub_cancel]; ring

theorem g_lower {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : -rt x ≤ g x := by
  have ha := rt_pos hx.1
  have hb := rt_pos (sub_pos.mpr hx.2)
  have hc := rt_cube (sub_nonneg.mpr hx.2.le)
  dsimp only [g]
  generalize rt x = a, rt (1-x) = b at ha hb hc ⊢
  have hb1 : b ≤ 1 := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 1) (by decide : (3:ℕ) ≠ 0)
    rw [one_pow,hc] at h'
    linarith [hx.1]
  have h1 : (1:ℝ)/3 ≤ 1/(1+b+b^2) := by
    field_simp
    nlinarith
  have h2 : (1:ℝ)/(1+a+a^2) ≤ 1 := by field_simp; nlinarith
  calc
    -a ≤ 3/2*a*b * ((1:ℝ)/3-1) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) (by positivity)

theorem f_upper {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : f x ≤ 1/2 := by
  have h := concave.2 hx (show 1-x ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [hx.1,hx.2])
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, f_symm] at h
  rw [show 1/2*x + 1/2*(1-x) = 1/2 by ring] at h
  suffices hh : f (1/2) ≤ 1/2 by linarith
  have hp := rt_pos (by norm_num : (0:ℝ) < 1/2)
  have hc := rt_cube (by norm_num : (0:ℝ) ≤ 1/2)
  dsimp only [f]
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  generalize rt (1/2) = a at hp hc ⊢
  have hu : a ≤ 4/5 := by
    by_contra! h'
    have h'' := pow_lt_pow_left₀ h' (by norm_num : (0:ℝ) ≤ 4/5) (by decide : (3:ℕ) ≠ 0)
    rw [hc] at h''
    norm_num at h''
  rw [show a^5*a^5=(a^3)^3*a by ring, show a^4=a^3*a by ring,hc]
  field_simp
  linarith

end Shell
theorem T_lower {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    -(1:ℝ)/(2*((a+b:ℕ):ℝ)^2) ≤ T a b := by
  have hpos : 0 < (↑(a+b) : ℝ) := by positivity
  have hx : (a:ℝ) / ↑(a+b) ∈ Ioo (0:ℝ) 1 := by
    refine ⟨by positivity, (div_lt_one hpos).mpr ?_⟩
    exact_mod_cast (show a < a+b by omega)
  have h := Shell.f_upper hx
  rw [Shell.identity ha hb] at h
  field_simp
  linarith


namespace Shell

theorem upper_sum (c : ℕ) (hc : 2 ≤ c) :
    (∑ j ∈ Icc 1 (c-1), f ((j:ℝ) / c)) ≤ 2*(c:ℝ)*(1/cr c)+1/2 := by
  let F (i : ℕ) := 2*(c:ℝ)*g ((i:ℝ)/c) - f ((i:ℝ)/c)
  have hc1 : (1:ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hc0 : (0:ℝ) < c := by linarith
  have step (i : ℕ) (hi : i ∈ Ico 1 (c-1)) :
      2 * f ((i:ℝ)/c) ≤ F (i+1) - F i := by
    have him := mem_Ico.mp hi
    have hl : (0:ℝ) < i := by exact_mod_cast him.1
    have hr : (i:ℝ)+1 < c := by exact_mod_cast (show i + 1 < c by omega)
    have h := trapezoid (div_pos hl hc0)
      ((div_lt_one hc0).mpr hr)
      ((div_lt_div_iff_of_pos_right hc0).mpr (show (i:ℝ) < i+1 by linarith))
    rw [show ((i:ℝ)+1)/c-i/c=1/c by ring] at h
    have ht := mul_le_mul_of_nonneg_left h hc0.le
    rw [← mul_assoc, mul_one_div, div_self hc0.ne'] at ht
    dsimp [F]; push_cast; linarith
  have hs := sum_le_sum step
  rw [←mul_sum,sum_Ico_sub F (by omega)] at hs
  have hcx : ((c-1:ℕ):ℝ)/c=1-1/c := by
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_div,div_self hc0.ne']
  dsimp only [F] at hs
  rw [hcx,Nat.cast_one,g_symm,f_symm] at hs
  have hm : 1/(c:ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨one_div_pos.mpr hc0,(div_lt_one hc0).mpr hc1⟩
  have hg := g_lower hm
  have he : rt (1/(c:ℝ)) = 1/cr c := by
    unfold rt cr
    rw [Real.div_rpow (by norm_num) hc0.le,Real.one_rpow]
  rw [he] at hg
  rw [show Icc 1 (c-1) = Ico 1 (c-1+1) by ext; simp,
    sum_Ico_succ_top (show 1 ≤ c-1 by omega),hcx,f_symm]
  linarith only [hs,mul_le_mul_of_nonneg_left hg hc0.le,f_upper hm]

def pot (c : ℕ) := 6 / cr c + 1/(2*(c:ℝ))

theorem lower_sum (c : ℕ) (hc : 2 ≤ c) :
    pot c - pot (c-1) ≤ ∑ j ∈ Icc 1 (c-1), T j (c-j) := by
  have hc0 : 1 ≤ c := by omega
  have hcp : 1 ≤ c-1 := by omega
  have wc : (0:ℝ) < c := by positivity
  have h := upper_sum c hc
  have hs : (∑ a ∈ Icc 1 (c-1), f ((a:ℝ)/c)) =
      -((c:ℝ)^2) * ∑ a ∈ Icc 1 (c-1), T a (c-a) := by
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hah := mem_Icc.mp ha
    have hh := identity hah.1 (show 1 ≤ c-a by omega)
    rwa [Nat.add_sub_of_le (by omega : a ≤ c)] at hh
  rw [hs] at h
  have hw : (0:ℝ) < ↑(c-1) := by positivity
  have hroot := cr_pos hc0
  have hpre := cr_pos hcp
  have hh : 1/(3*cr c^4) ≤ 1/cr (c-1) - 1/cr c :=
    Row.step_one hpre (Row.cr_le hcp (by omega)) (by
      rw [cr_cube, cr_cube, Nat.cast_sub hc0,Nat.cast_one]; ring)
  rw [show cr c^4=cr c * (c:ℝ) by rw [←cr_cube c]; ring] at hh
  have hplain : 1/(2*(c:ℝ)^2) ≤ 1/(2*↑(c-1)) - 1/(2*(c:ℝ)) := by
    field_simp
    rw [Nat.cast_sub hc0,Nat.cast_one]
    linarith
  have hs' : -(2*(c:ℝ)*(1/cr c)+1/2)/(c:ℝ)^2 ≤
       ∑ a ∈ Icc 1 (c-1), T a (c-a) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold pot
  rw [show -(2*(c:ℝ)*(1/cr c)+1/2)/(c:ℝ)^2 =
       -6*(1/(3*(cr c*(c:ℝ)))) - 1/(2*(c:ℝ)^2) by field_simp; ring] at hs'
  linear_combination 6*hh + hplain + hs'

end Shell

theorem complete_lower {N k : ℕ} (hk : k ≤ N) : -(13:ℝ)/2 ≤ box N (complete k) := by
  let R := Icc 1 N ×ˢ Icc 1 N
  let A := R.filter fun p => p.1 + p.2 ≤ k
  let B := (Icc 2 k).sigma fun c => Icc 1 (c-1)
  have he : (∑ p ∈ A, T p.1 p.2) = ∑ p ∈ B, T p.2 (p.1-p.2) := by
    refine sum_bij' (fun p _ => ⟨p.1+p.2,p.1⟩) (fun p _ => (p.2,p.1-p.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A, R, B, mem_filter, mem_product, mem_Icc, mem_sigma] at *
      omega
    · intro p hp
      simp only [A, R, B, mem_filter, mem_product, mem_Icc, mem_sigma] at *
      omega
    · intro p hp
      simp
    · rintro ⟨c,a⟩ hp
      simp only [B, mem_sigma, mem_Icc] at hp
      simp [Nat.add_sub_of_le (show a ≤ c by omega)]
    · intro p _
      simp
  change -(13:ℝ)/2 ≤ (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, complete k a b)
  rw [← sum_product' (f := complete k)]
  unfold complete
  rw [← sum_filter]
  change -(13:ℝ)/2 ≤ (∑ p ∈ A, T p.1 p.2)
  rw [he]
  unfold B
  rw [sum_sigma]
  by_cases hk' : 1 ≤ k
  · have hset : Icc 2 k = Ico 2 (k+1) := by ext; simp
    rw [hset]
    have hstep (i : ℕ) (hi : i ∈ Ico 2 (k+1)) :
        Shell.pot ((i+1)-1) - Shell.pot (i-1) ≤
          ∑ a ∈ Icc 1 (i-1), T a (i-a) := by
      simpa using Shell.lower_sum i (mem_Ico.mp hi).1
    have hh := sum_le_sum hstep
    rw [sum_Ico_sub (fun j => Shell.pot (j-1)) (show 2 ≤ k+1 by omega)] at hh
    refine le_trans ?_ hh
    simp only [Nat.add_sub_cancel, show 2-1=(1:ℕ) by decide, Shell.pot, show cr 1 = 1 by simp [cr], Nat.cast_one]
    have hp := cr_pos hk'
    have hz : (0:ℝ) ≤ 6/cr k + 1/(2*(k:ℝ)) := by positivity
    linarith
  · rw [Icc_eq_empty_of_lt (by omega : k < 2),sum_empty]; norm_num
end Peng.Critical
