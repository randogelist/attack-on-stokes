import CollatzUniformPrefixBound.Spine.Fourier
import CollatzUniformPrefixBound.Spine.Tails
import CollatzUniformPrefixBound.Spine.Pair

/-! Primitive character cancellation of order m+3 suffices for order m
in the joint histogram. All constants are independent of the word length. -/
noncomputable section
namespace CollatzUniformPrefixBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def PrimitiveDecay (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℕ) (z : Res h), z * 3^h ≠ 0 →
    ∀ t i j : ℕ, i+j = h → ((i:ℝ)+1)^k * coeff h z t i j ≤ C

theorem central_bound {C : ℝ} {a b h i k : ℕ} (hC : 0 ≤ C)
    (hi : i ≤ h) (hd : (3:ℝ)^(h+1) ≤ 3^128 * (2:ℝ)^b)
    (hf : ∀ z : Res h, z * 3^h ≠ 0 → ((i:ℝ)+1)^k * coeff h z a i (h-i) ≤ C) :
    ((i:ℝ)+1)^k * defect h (layer a b h i) ≤
      3 * (3^128 + (b:ℝ)) * C * (2:ℝ)^(a+b) := by
  let R := ((i:ℝ)+1)^k
  have hR : 0 < R := by unfold R; positivity
  have hs (z : Res h) (hz : z * 3^h ≠ 0) :
      ‖cyclicFT (sMass a h i (h-i)) z‖ ≤ C * 2^a / R := by
    rw [le_div_iff₀ hR, mul_comm _ R]
    have hb := hf z hz
    rw [coeff, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hb
    exact hb
  have he : defect h (layer a b h i) ≤
      3 * ((3^128 + (b:ℝ)) * (2:ℝ)^b) * (C * 2^a / R) :=
    fourier_energy h (pMass a b h (h-i)) (sMass a h i (h-i))
      ((3^128 + (b:ℝ)) * (2:ℝ)^b) (C * 2^a / R)
      (p_energy_bound (a := a) (j := h-i) hd) (by positivity) (by positivity) hs
  calc
    _ ≤ R * (3 * ((3^128 + (b:ℝ)) * (2:ℝ)^b) * (C * 2^a / R)) :=
      mul_le_mul_of_nonneg_left he hR.le
    _ = _ := by rw [pow_add (2:ℝ) a b]; field_simp <;> ring

private theorem scale_center {a b n i : ℕ} (hat : a+b+1 ≤ 128*(n+1)) (hi : n ≤ i)
    (k : ℕ) :
    ((a:ℝ)+b+1)^k ≤ (128:ℝ)^k * ((i:ℝ)+1)^k := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast
    (show a+b+1 ≤ 128*(i+1) by omega)) k

private theorem scale_edge {a b n : ℕ} (hat : a+b+1 ≤ 128*(n+1))
    (k : ℕ) {B : ℝ} (hb : ((n:ℝ)+1)^k * (3/4:ℝ)^n ≤ B) :
    ((a:ℝ)+b+1)^k * (3/4:ℝ)^n ≤ (128:ℝ)^k * B := by
  refine (mul_le_mul_of_nonneg_right (scale_center hat (le_refl n) k)
    (by positivity : 0 ≤ (3/4:ℝ)^n)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem weighted_layers {a b k : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hl : ∀ h ≤ a+b, ∀ i ≤ h, ((a:ℝ)+b+1)^k * defect h (layer a b h i) ≤ R) :
    ((a:ℝ)+b+1)^k * err (a+b) ≤ ((a:ℝ)+b+1)^2 * R := by
  let V := ((a:ℝ)+b+1)^k
  have hv : 0 < V := by unfold V; positivity
  have he := error_layers a b (div_nonneg hR hv.le) (fun h hh i hi =>
    (le_div_iff₀ hv).mpr ((mul_comm _ V).le.trans (hl h hh i hi)))
  calc
    _ ≤ V * (((a:ℝ)+b+1)^2 * (R / V)) := mul_le_mul_of_nonneg_left he hv.le
    _ = _ := by field_simp <;> ring

theorem joint_of_primitive (m : ℕ) (hp : PrimitiveDecay (m+3)) : Joint m := by
  obtain ⟨C,hC,hf⟩ := hp
  obtain ⟨B,hB,hb⟩ := geom_cost (m+3) (by norm_num : (0:ℝ) < 3/4) (by norm_num)
  let A := (128:ℝ)^(m+3) * (4*B + 3*(3^128+1)*C)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  intro t ht
  let n := t/128
  let r := t%128
  have hr : r < 128 := Nat.mod_lt _ (by norm_num)
  have ht' : t = 4*n+(124*n+r) := by unfold n r; omega
  suffices hh : ∀ a b : ℕ, a = 4*n → b = 124*n+r →
      ((a+b:ℕ):ℝ)^m * err (a+b) ≤ A * (2:ℝ)^(a+b) by
    rw [ht']
    exact hh _ _ rfl rfl
  intro a b ha hb'
  let U := (a:ℝ)+b+1
  have hu : 0 < U := by unfold U; positivity
  have h1 : 1 ≤ U := by unfold U; linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have hs : a+b+1 ≤ 128*(n+1) := by omega
  have hh (h : ℕ) (_ : h ≤ a+b) (i : ℕ) (hi : i ≤ h) :
      U^(m+3) * defect h (layer a b h i) ≤ A * U * (2:ℝ)^(a+b) := by
    by_cases hcase : i < n ∨ 76*n+r < h
    · have hsmall : defect h (layer a b h i) ≤
          4 * ((3/4:ℝ)^n * 2^(a+b)) := by
        rw [ha,hb']
        exact off_center hi hcase
      refine (mul_le_mul_of_nonneg_left hsmall (pow_nonneg hu.le (m+3))).trans ?_
      calc
        _ = 4 * (U^(m+3) * (3/4:ℝ)^n) * 2^(a+b) := by ring
        _ ≤ 4 * ((128:ℝ)^(m+3) * B) * 2^(a+b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (scale_edge hs (m+3) (hb n)) (by norm_num)) (by positivity)
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine le_trans ?_ (le_mul_of_one_le_right hA h1)
          unfold A
          rw [mul_left_comm (4:ℝ)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · push Not at hcase
      have hd : (3:ℝ)^(h+1) ≤ 3^128 * (2:ℝ)^b := by
        rw [hb']
        exact small_modulus hr hcase.2
      have ht₁ := central_bound (a := a) (k := m+3) hC hi hd
        (fun z hz => hf h z hz a i (h-i) (by omega))
      have ht₂ : 3^128 + (b:ℝ) ≤ (3^128+1)*U := by
        have hle : (b:ℝ) ≤ U := by unfold U; linarith [Nat.cast_nonneg (α := ℝ) a]
        rw [add_mul, one_mul]
        exact add_le_add (le_mul_of_one_le_right (by positivity) h1) hle
      calc
        _ ≤ (128:ℝ)^(m+3) * ((i:ℝ)+1)^(m+3) * defect h (layer a b h i) :=
          mul_le_mul_of_nonneg_right (scale_center hs hcase.1 _)
            (sum_nonneg (fun _ _ => abs_nonneg _))
        _ ≤ (128:ℝ)^(m+3) * (3 * (3^128+(b:ℝ)) * C * 2^(a+b)) := by
          rw [mul_assoc ((128:ℝ)^(m+3)) (((i:ℝ)+1)^(m+3)) (defect h (layer a b h i))]
          exact mul_le_mul_of_nonneg_left ht₁ (by positivity)
        _ ≤ (128:ℝ)^(m+3) * (3 * ((3^128+1)*U) * C * 2^(a+b)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ (by norm_num)) hC)
            (by positivity)) (by positivity)
        _ ≤ _ := by
          have hz : (128:ℝ)^(m+3) * (3*(3^128+1)*C) ≤ A :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
          calc
            _ = (128:ℝ)^(m+3) * (3*(3^128+1)*C) * U * 2^(a+b) := by ac_rfl
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hz hu.le) (by positivity)
  have hl := weighted_layers (a := a) (b := b) (k := m+3)
    (show 0 ≤ A * U * (2:ℝ)^(a+b) by positivity) hh
  have hnn : 0 ≤ err (a+b) :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  have hle : ((a+b:ℕ):ℝ) ≤ U := by unfold U; push_cast; linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle m) hnn).trans ?_
  refine le_of_mul_le_mul_left ?_ (pow_pos hu 3)
  change U^(m+3)*err (a+b) ≤ U^2*(A*U*2^(a+b)) at hl
  calc
    _ = U^(m+3) * err (a+b) := by rw [pow_add U m 3]; ring
    _ ≤ U^2 * (A * U * 2^(a+b)) := hl
    _ = _ := by ring

end CollatzUniformPrefixBound
end
