import URHStrong.Spine.Arithmetic

/-! Completing the square for the full grid and for an eligible block.
These estimates apply to the half-form before the floor errors. -/
set_option autoImplicit false
noncomputable section
namespace URHStrong.Moments

theorem full_budget (m d b : ℕ) (L S V : ℝ) (hm : 0 < (m:ℝ))
    (h : 2*L + 4*((m:ℝ)*L)^2/(4:ℝ)^d ≤ (b:ℝ)) :
    -(V^2/(8*(m:ℝ)^2)) ≤ (b:ℝ)*(S^2/2) - L * ((S + V/2^d)*S) := by
  have hp : (4:ℝ)^d = ((2:ℝ)^d)^2 := by
    rw [← pow_mul (2:ℝ) d 2, Nat.mul_comm d 2, pow_mul (2:ℝ) 2 d,
      show (2:ℝ)^2 = 4 by norm_num]
  have hs : 0 ≤ S^2/2 := by positivity
  have hn : 0 ≤ (2*L + 4*((m:ℝ)*L)^2/(4:ℝ)^d) * (S^2/2)
      - L * ((S + V/2^d)*S) + V^2/(8*(m:ℝ)^2) := by
    rw [hp]
    calc
      0 ≤ (2*(m:ℝ)*L*S/2^d - V/(2*(m:ℝ)))^2 / 2 := by positivity
      _ = _ := by field_simp <;> ring
  linarith only [hn, mul_le_mul_of_nonneg_right h hs]

theorem block_budget (m b e : ℕ) (Z G S V : ℝ) (hm : 0 < (m:ℝ))
    (hb : 2*(e+1) ≤ b) (hG : 0 < G) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hz : (m:ℝ)*Z ≤ 2*G) :
    -(V^2/(8*(m:ℝ)^2)) ≤ (b:ℝ)*(S^2/2) - (e:ℝ)*S^2 - Z * (7/20 * V * S / G) := by
  have hb' : (e:ℝ)*S^2 + S^2 ≤ (b:ℝ)*(S^2/2) := by
    have hc : 2*((e:ℝ)+1) ≤ (b:ℝ) := by exact_mod_cast hb
    calc
      _ = 2*((e:ℝ)+1)*(S^2/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  have hz' : Z ≤ 2*G/(m:ℝ) := by
    apply (le_div_iff₀ hm).mpr
    rw [mul_comm Z (m:ℝ)]
    exact hz
  have hz'' := mul_le_mul_of_nonneg_right hz'
    (show 0 ≤ 7/20 * V * S / G by positivity)
  have hn : 0 ≤ S^2 - 2*G/(m:ℝ) * (7/20 * V * S / G) + V^2/(8*(m:ℝ)^2) := by
    calc
      0 ≤ (S - 7*V/(20*(m:ℝ)))^2 + V^2/(400*(m:ℝ)^2) := by positivity
      _ = _ := by field_simp <;> ring
  linarith only [hb', hz'', hn]

end URHStrong.Moments
end
