import Mathlib

/-! Interpolate lower bounds for the two geometric means on a planar cone. -/

namespace OldroydBConcentration

private lemma cone_geom_mean {s t x y X Y U W : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : 0 ≤ U) (hw : 0 ≤ W)
    (hu2 : U ^ 2 ≤ x * X) (hw2 : W ^ 2 ≤ y * Y) :
    s * U + t * W ≤ Real.sqrt ((s * x + t * y) * (s * X + t * Y)) := by
  have cross : 2 * U * W ≤ x * Y + y * X := by
    have prod : U ^ 2 * W ^ 2 ≤ x * X * (y * Y) :=
      mul_le_mul hu2 hw2 (sq_nonneg W) (mul_nonneg hx hX)
    have diff := sq_nonneg (x * Y - y * X)
    apply (sq_le_sq₀ (by positivity : 0 ≤ 2 * U * W)
      (by positivity : 0 ≤ x * Y + y * X)).mp
    linear_combination 4 * prod + diff
  have hrad : 0 ≤ (s * x + t * y) * (s * X + t * Y) := by positivity
  apply (sq_le_sq₀ (by positivity : 0 ≤ s * U + t * W)
    (Real.sqrt_nonneg ((s * x + t * y) * (s * X + t * Y)))).mp
  rw [Real.sq_sqrt hrad]
  have l := mul_le_mul_of_nonneg_left hu2 (sq_nonneg s)
  have r := mul_le_mul_of_nonneg_left hw2 (sq_nonneg t)
  have m := mul_le_mul_of_nonneg_left cross (mul_nonneg hs ht)
  linear_combination l + m + r

private lemma cone_combine {s t a b d e q c U V W Z : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hleft : a^2+a*b+b^2 ≤ q*a*U + c*b*V)
    (hright : d^2+d*e+e^2 ≤ q*d*W+c*e*Z)
    (hmix : 2*a*d+a*e+b*d+2*b*e ≤ q*(a*W+d*U)+c*(b*Z+e*V)) :
    (s*a+t*d)^2 + (s*a+t*d)*(s*b+t*e) + (s*b+t*e)^2 ≤
      q*(s*a+t*d)*(s*U+t*W) + c*(s*b+t*e)*(s*V+t*Z) := by
  have l := mul_le_mul_of_nonneg_left hleft (sq_nonneg s)
  have r := mul_le_mul_of_nonneg_left hright (sq_nonneg t)
  have m := mul_le_mul_of_nonneg_left hmix (mul_nonneg hs ht)
  linear_combination l + m + r

/-- The two endpoint bounds and their mixed coefficient suffice throughout
the sector bounded by the rays through (a,b) and (d,e). -/
lemma cone_bound {i n a b d e q c U V W Z : ℝ}
    (hi : 0 ≤ i) (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W) (hz : 0 ≤ Z)
    (hdet : d*b > a*e) (hlo : a*n ≤ b*i) (hhi : e*i ≤ d*n)
    (hu2 : U^2 ≤ a*(a+b)) (hv2 : V^2 ≤ b*(a+b))
    (hw2 : W^2 ≤ d*(d+e)) (hz2 : Z^2 ≤ e*(d+e))
    (hleft : a^2+a*b+b^2 ≤ q*a*U + c*b*V)
    (hright : d^2+d*e+e^2 ≤ q*d*W+c*e*Z)
    (hmix : 2*a*d+a*e+b*d+2*b*e ≤ q*(a*W+d*U)+c*(b*Z+e*V)) :
    i^2+i*n+n^2 ≤ q*i*Real.sqrt (i*(i+n)) + c*n*Real.sqrt (n*(i+n)) := by
  let s := (d*n - e*i) / (d*b - a*e)
  let t := (b*i - a*n) / (d*b - a*e)
  have hpos : 0 < d*b - a*e := sub_pos.mpr hdet
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hhi) hpos.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hpos.le
  have hi' : s*a + t*d = i := by
    dsimp only [s, t]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hpos.ne']
    ring
  have hn' : s*b + t*e = n := by
    dsimp only [s, t]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hpos.ne']
    ring
  have hsum : s*(a+b) + t*(d+e) = i+n := by
    linear_combination hi' + hn'
  have h₁ := cone_geom_mean hs ht ha hd (add_nonneg ha hb) (add_nonneg hd he)
    hu hw hu2 hw2
  have h₂ := cone_geom_mean hs ht hb he (add_nonneg ha hb) (add_nonneg hd he)
    hv hz hv2 hz2
  have h := cone_combine hs ht hleft hright hmix
  rw [hi', hsum] at h₁
  rw [hn', hsum] at h₂
  rw [hi', hn'] at h
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hq hi))
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hc hn)))

end OldroydBConcentration
