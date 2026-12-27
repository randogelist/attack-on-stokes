import OldroydBConcentration.Spine.Cone

/-! Exact integer certificates for interpolation between two rays. -/

namespace OldroydBConcentration

/-- The two rays have unscaled coordinates. The two coefficients and
the four lower bounds for square roots are all in billionths. -/
def natCone (a b d e q c U V W Z : ℕ) : Bool :=
  decide (
    d*b > a*e ∧
    U^2 ≤ 1000000000^2 * (a*(a+b)) ∧
    V^2 ≤ 1000000000^2 * (b*(a+b)) ∧
    W^2 ≤ 1000000000^2 * (d*(d+e)) ∧
    Z^2 ≤ 1000000000^2 * (e*(d+e)) ∧
    1000000000^2 * (a^2+a*b+b^2) ≤ q*(a*U) + c*(b*V) ∧
    1000000000^2 * (d^2+d*e+e^2) ≤ q*(d*W) + c*(e*Z) ∧
    1000000000^2 * (2*a*d+a*e+b*d+2*b*e) ≤ q*(a*W+d*U) + c*(b*Z+e*V))

private lemma cone_unscale_square {s u X : ℝ} (hs : 0 < s) (h : u^2 ≤ s^2*X) :
    (u/s)^2 ≤ X := by
  rw [div_pow, div_le_iff₀ (pow_pos hs 2), mul_comm X]
  exact h

private lemma cone_unscale_linear {s q c X Y p : ℝ} (hs : 0 < s)
    (h : s^2*p ≤ q*X + c*Y) : p ≤ q/s*(X/s) + c/s*(Y/s) := by
  calc
    p ≤ (q*X + c*Y)/s^2 := by
      apply (le_div_iff₀ (pow_pos hs 2)).mpr
      rw [mul_comm p]
      exact h
    _ = q/s*(X/s) + c/s*(Y/s) := by
      simp only [div_mul_div_comm, add_div, sq]

/-- A successful integer check implies the real kernel bound on the entire cone. -/
theorem natCone_sound {a b d e q c U V W Z i n : ℕ}
    (ok : natCone a b d e q c U V W Z = true)
    (hlo : a*n ≤ b*i) (hhi : e*i ≤ d*n) :
    (i:ℝ)^2 + (i:ℝ)*n + (n:ℝ)^2 ≤
      ((q:ℝ)/1000000000) * i * Real.sqrt ((i:ℝ)*(i+n)) +
      ((c:ℝ)/1000000000) * n * Real.sqrt ((n:ℝ)*(i+n)) := by
  unfold natCone at ok
  obtain ⟨hdet, hu, hv, hw, hz, hl, hr, hm⟩ := of_decide_eq_true ok
  have hs : (0:ℝ) < 1000000000 := by norm_num
  try simp only [Nat.cast_add]
  refine cone_bound (i := (i:ℝ)) (n := (n:ℝ))
    (a := (a:ℝ)) (b := (b:ℝ)) (d := (d:ℝ)) (e := (e:ℝ))
    (q := (q:ℝ)/1000000000) (c := (c:ℝ)/1000000000)
    (U := (U:ℝ)/1000000000) (V := (V:ℝ)/1000000000)
    (W := (W:ℝ)/1000000000) (Z := (Z:ℝ)/1000000000)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hdet) (by exact_mod_cast hlo) (by exact_mod_cast hhi)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply cone_unscale_square hs
    exact_mod_cast hu
  · apply cone_unscale_square hs
    exact_mod_cast hv
  · apply cone_unscale_square hs
    exact_mod_cast hw
  · apply cone_unscale_square hs
    exact_mod_cast hz
  · have h : (1000000000:ℝ)^2 * ((a:ℝ)^2+(a:ℝ)*b+(b:ℝ)^2) ≤
        (q:ℝ)*((a:ℝ)*U) + (c:ℝ)*((b:ℝ)*V) := by exact_mod_cast hl
    simpa only [mul_assoc, mul_div_assoc] using cone_unscale_linear hs h
  · have h : (1000000000:ℝ)^2 * ((d:ℝ)^2+(d:ℝ)*e+(e:ℝ)^2) ≤
        (q:ℝ)*((d:ℝ)*W) + (c:ℝ)*((e:ℝ)*Z) := by exact_mod_cast hr
    simpa only [mul_assoc, mul_div_assoc] using cone_unscale_linear hs h
  · have h : (1000000000:ℝ)^2 * (2*(a:ℝ)*d+(a:ℝ)*e+(b:ℝ)*d+2*(b:ℝ)*e) ≤
        (q:ℝ)*((a:ℝ)*W+(d:ℝ)*U) + (c:ℝ)*((b:ℝ)*Z+(e:ℝ)*V) := by
      exact_mod_cast hm
    simpa only [add_div, mul_div_assoc] using cone_unscale_linear hs h

end OldroydBConcentration
