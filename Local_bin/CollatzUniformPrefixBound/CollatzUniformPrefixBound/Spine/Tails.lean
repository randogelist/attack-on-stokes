import CollatzUniformPrefixBound.Spine.Layers
import CollatzUniformPrefixBound.Spine.TiltBounds
import CollatzPrefixCount.Spine.Mix

noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open ConditionalClosure.Reciprocal20
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem geom_cost (k : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ((n:ℝ)+1)^k * q^n ≤ B := by
  let c := -Real.log q
  have hc : 0 < c := neg_pos.mpr (Real.log_neg hq hq')
  refine ⟨expConstant k * Real.exp c / c^k, div_nonneg
    (mul_nonneg (expConstant_pos k).le (Real.exp_pos _).le) (by positivity), ?_⟩
  intro n
  have he : Real.exp (c * ((n:ℝ)+1)) * q^n = Real.exp c := by
    rw [mul_add, mul_one, Real.exp_add, mul_comm c, Real.exp_nat_mul]
    rw [show Real.exp c = q⁻¹ by unfold c; rw [Real.exp_neg, Real.exp_log hq]]
    rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, one_mul]
  rw [le_div_iff₀ (by positivity)]
  let v := c * ((n:ℝ)+1)
  have hv : 0 ≤ v := by unfold v; positivity
  calc
    _ = v ^ k * q^n := by dsimp [v]; rw [mul_pow]; ring
    _ ≤ expConstant k * Real.exp (v/2) * q^n :=
      mul_le_mul_of_nonneg_right (poly_exp k hv) (by positivity)
    _ ≤ expConstant k * Real.exp v * q^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (expConstant_pos _).le) (by positivity)
    _ = _ := by
      change expConstant k * Real.exp (c * ((n:ℝ)+1)) * q^n = _
      rw [mul_assoc, he]

theorem low_slice {n i : ℕ} (hi : i < n) :
    ((slice (4*n) i).card:ℝ) ≤ (3/4:ℝ)^n * 2^(4*n) := by
  calc
    _ = ((slice (4*n) i).card:ℝ) * (1/2:ℝ)^i * 2^i := by
      rw [mul_assoc, ← mul_pow, show (1/2:ℝ)*2 = 1 by norm_num, one_pow, mul_one]
    _ ≤ (1+1/2:ℝ)^(4*n) * 2^n :=
      mul_le_mul (tilt _ _ (by norm_num : (0:ℝ) ≤ 1/2))
        (pow_le_pow_right₀ (by norm_num) hi.le) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [pow_mul (1+1/2:ℝ) 4 n, pow_mul (2:ℝ) 4 n,
        ← mul_pow ((1+1/2:ℝ)^4) 2 n, ← mul_pow (3/4:ℝ) (2^4) n]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem high_slice {a b h i n r : ℕ} (ht : a+b = 128*n+r) (hi : i ≤ h)
    (hh : 76*n + r < h) :
    ((slice a i).card : ℝ) * (slice b (h-i)).card ≤ (3/4:ℝ)^n * 2^(a+b) := by
  let w := (3/2:ℝ)
  have hw : 1 ≤ w := by norm_num [w]
  have hw' : 0 < w := by norm_num [w]
  have htilt := mul_le_mul (tilt a i hw'.le) (tilt b (h-i) hw'.le)
    (by positivity) (by positivity)
  have hs : ((slice a i).card:ℝ) * (slice b (h-i)).card * w^(76*n+r) ≤ (1+w)^(a+b) := by
    calc
      _ ≤ ((slice a i).card:ℝ) * (slice b (h-i)).card * w^h :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hh.le) (by positivity)
      _ = (((slice a i).card:ℝ) * w^i) * (((slice b (h-i)).card:ℝ) * w^(h-i)) := by
        rw [show w^h = w^i * w^(h-i) by rw [← pow_add, Nat.add_sub_of_le hi]]
        ring
      _ ≤ (1+w)^a * (1+w)^b := htilt
      _ = _ := (pow_add _ _ _).symm
  refine le_of_mul_le_mul_right ?_ (pow_pos hw' (76*n+r))
  refine hs.trans ?_
  rw [ht, pow_add (1+w) (128*n) r, pow_mul (1+w) 128 n, pow_add (2:ℝ) (128*n) r,
    pow_mul (2:ℝ) 128 n, pow_add w (76*n) r, pow_mul w 76 n]
  have hc : (1+w)^128 ≤ (3/4:ℝ) * 2^128 * w^76 := TiltBounds.residue
  have hd : 1+w ≤ 2*w := by linarith
  have hb := mul_le_mul (pow_le_pow_left₀ (by positivity) hc n)
    (pow_le_pow_left₀ (by positivity) hd r) (by positivity) (by positivity)
  simp only [mul_pow] at hb
  exact hb.trans (le_of_eq (by ac_rfl))

theorem small_modulus {n r h : ℕ} (hr : r < 128) (hh : h ≤ 76*n+r) :
    (3:ℝ)^(h+1) ≤ 3^128 * 2^(124*n+r) := by
  calc
    _ ≤ (3:ℝ)^(128+76*n) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by
      rw [pow_add (3:ℝ) 128 (76*n), pow_mul (3:ℝ) 76 n]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (pow_le_pow_left₀ (by positivity) TiltBounds.modulus n).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega))

theorem off_center {i n r h : ℕ} (hi : i ≤ h) (ho : i < n ∨ 76*n+r < h) :
    defect h (layer (4*n) (124*n+r) h i) ≤
      4 * ((3/4:ℝ)^n * 2^(4*n+(124*n+r))) := by
  refine (layer_basic _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rcases ho with hlow|hhigh
  · rw [pow_add (2:ℝ) (4*n) (124*n+r), ← mul_assoc]
    exact mul_le_mul (low_slice hlow) (slice_bound _ _) (by positivity) (by positivity)
  · exact high_slice (by omega) hi hhigh

end CollatzUniformPrefixBound
end
