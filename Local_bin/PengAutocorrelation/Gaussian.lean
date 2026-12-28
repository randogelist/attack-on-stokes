import GaussBase
import TaylorPrimitive
import TaylorBound

/-! A rational polynomial enclosure of the window integral with an absolute
error independent of s and q. -/
noncomputable section
namespace Peng.Cert
open Real

def err (x : ℝ) := area x - primitive 192 (clip x)

lemma err_out {a b : ℝ} (hab : a ≤ b) (he : clip a = clip b)
    (h : ∀ t ∈ Set.Ioo a b, 7 ≤ |t|) : errorOK err a b := by
  have hh := errorOK.mvt area bell area_deriv hab (fun t ht => by
    rw [abs_of_pos (show 0 < bell t from Real.exp_pos _)]
    exact exp_far (h t ht))
  unfold errorOK err
  rw [he,sub_sub_sub_cancel_right]
  exact hh

lemma err_low {a b : ℝ} (hab : a ≤ b) (hb : b ≤ -7) : errorOK err a b := by
  refine err_out hab ?_ ?_
  · unfold clip
    rw [max_eq_left ((min_le_right _ _).trans (hab.trans hb)),
      max_eq_left ((min_le_right _ _).trans hb)]
  · intro t ht
    exact le_trans (by linarith [ht.2]) (neg_le_abs t)

lemma err_high {a b : ℝ} (hab : a ≤ b) (ha : 7 ≤ a) : errorOK err a b := by
  refine err_out hab ?_ ?_
  · unfold clip
    rw [min_eq_left ha, min_eq_left (ha.trans hab)]
  · intro t ht
    exact le_trans (ha.trans ht.1.le) (le_abs_self t)

lemma err_mid {a b : ℝ} (ha : -7 ≤ a) (hab : a ≤ b) (hb : b ≤ 7) :
    errorOK err a b := by
  let f (x : ℝ) := area x - primitive 192 x
  let g (x : ℝ) := bell x - trunc 192 (x^2)
  have he (t : ℝ) : HasDerivAt f (g t) t := (area_deriv t).fun_sub (primitive_deriv 192 t)
  have hh : errorOK f a b := by
    refine errorOK.mvt f g he hab (fun t ht => ?_)
    have hu : t^2 ≤ 49 := by nlinarith only [ha,hb,ht.1,ht.2]
    exact (trunc_192 _ (sq_nonneg _) hu).trans (by unfold eps; norm_num)
  unfold errorOK err clip
  rw [min_eq_right hb, min_eq_right (hab.trans hb), max_eq_right ha,
    max_eq_right (ha.trans hab)]
  exact hh

lemma err_all {a b : ℝ} (hab : a ≤ b) : errorOK err a b := by
  by_cases hb : b ≤ -7
  · exact err_low hab hb
  by_cases ha : 7 ≤ a
  · exact err_high hab ha
  have hmid {x : ℝ} (h1 : -7 ≤ x) (h2 : x ≤ 7) (h3 : x ≤ b) :
      errorOK err x b := by
    rcases le_total b 7 with h|h
    · exact err_mid h1 h3 h
    · exact (err_mid h1 h2 le_rfl).trans (err_high h le_rfl)
  rcases le_total (-7) a with h|h
  · exact hmid h (le_of_not_ge ha) hab
  · exact (err_low h le_rfl).trans (hmid le_rfl (by norm_num) (le_of_not_ge hb))

def approxG (s q : ℝ) := s *
  (primitive 192 (clip ((q+ell/2)/s)) - primitive 192 (clip ((q-ell/2)/s))) / ell

/-- Uniform error with no size restriction on the window argument. -/
theorem gaussian_enclosure {s : ℝ} (hs : 0 < s) (q : ℝ) :
    |G s q - approxG s q| ≤ 1/(10:ℝ)^20 := by
  let a := (q-ell/2)/s
  let b := (q+ell/2)/s
  have hh : a ≤ b := div_le_div_of_nonneg_right (by linarith only [ell_pos]) hs.le
  have he := err_all hh
  unfold errorOK err at he
  rw [G_exact hs,approxG, ← sub_div, ← mul_sub]
  rw [show (area ((q+ell/2)/s) - area ((q-ell/2)/s)) -
      (primitive 192 (clip ((q+ell/2)/s)) - primitive 192 (clip ((q-ell/2)/s))) =
      (area b - primitive 192 (clip b)) - (area a - primitive 192 (clip a))
      by dsimp [a,b];ring]
  rw [abs_div,abs_of_pos ell_pos,abs_mul,abs_of_pos hs]
  apply (div_le_iff₀ ell_pos).mpr
  refine (mul_le_mul_of_nonneg_left he hs.le).trans_eq ?_
  unfold eps
  dsimp only [a,b]
  field_simp
  ring

end Peng.Cert
