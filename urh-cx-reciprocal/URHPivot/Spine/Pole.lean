import URHPivot.Spine.Cauchy

/-! A lower bound for the pole contribution on the kernel of its linear functional. -/
set_option autoImplicit false

namespace URHConditional.Pivot

private theorem pole_entry (a b v w p : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    v * ((p / (5+a) + p / (5+b)) / (11+a+b)) * w +
      4*p * (v * (1 / (11+a+b)) * w) =
    4*p * ((v * (11/2+a) / (5+a)) * (1 / (11+a+b)) * (w * (11/2+b) / (5+b))) -
      p * ((v / (5+a)) * (w / (5+b))) := by
  have hx : 0 < 5+a := by positivity
  have hy : 0 < 5+b := by positivity
  have hxy : 0 < 11+a+b := by positivity
  field_simp [hx.ne', hy.ne', hxy.ne'] <;> ring

theorem pole_lower {n : ℕ} (a : Fin n → ℕ) (v : Fin n → ℚ) (p : ℚ)
    (hp : 0 ≤ p) (hz : p * (∑ i, v i / (5 + (a i : ℚ))) = 0) :
    -(4*p) * form (fun i j => 1 / (11 + (a i : ℚ) + (a j : ℚ))) v ≤
      form (fun i j => (p / (5+(a i : ℚ)) + p / (5+(a j : ℚ))) /
        (11+(a i : ℚ)+(a j : ℚ))) v := by
  let C : MatQ n := fun i j => 1 / (11 + (a i : ℚ) + (a j : ℚ))
  let U : MatQ n := fun i j => (p / (5+(a i : ℚ)) + p / (5+(a j : ℚ))) /
    (11+(a i : ℚ)+(a j : ℚ))
  let w (i : Fin n) : ℚ := v i * (11/2 + (a i : ℚ)) / (5 + (a i : ℚ))
  let S : ℚ := ∑ i, v i / (5 + (a i : ℚ))
  have hs : p * S = 0 := hz
  have hz2 : p * S^2 = 0 := by
    rw [pow_two, ← mul_assoc, hs, zero_mul]
  have square : p * S^2 =
      ∑ i, ∑ j, p * ((v i / (5 + (a i : ℚ))) * (v j / (5 + (a j : ℚ)))) := by
    dsimp only [S]
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hid : form U v + 4*p * form C v = 4*p * form C w - p * S^2 := by
    rw [square]
    simp only [form, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact pole_entry (a i) (a j) (v i) (v j) p (by positivity) (by positivity)
  have hn : 0 ≤ 4*p * form C w := mul_nonneg (by positivity) (cauchy_psd a w)
  change -(4*p) * form C v ≤ form U v
  linarith only [hid, hn, hz2]

#print axioms pole_lower

end URHConditional.Pivot
