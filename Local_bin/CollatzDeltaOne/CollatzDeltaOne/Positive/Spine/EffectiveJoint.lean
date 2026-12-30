import CollatzDeltaOne.Positive.Spine.EffectivePrimitive
import CollatzUniformPrefixBound.Spine.Joint

/-!
The joint histogram loses three powers in the split into odd counts and
layers. Use the explicit geometric and primitive bounds at order m + 3.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Effective
open Finset CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def jointCost (m : ℕ) : ℝ :=
  (128:ℝ)^(m+3) * (4 * geom (m+3) (3/4) + 3*(3^128+1) * coeffCost (m+3))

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

/-- Use any proved primitive coefficient bound at the required order. -/
theorem joint_bound_from (m : ℕ) (C : ℝ)
    (hc : 0 ≤ C ∧ ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      ((i:ℝ)+1)^(m+3) * coeff h z t i j ≤ C) :
    let A := (128:ℝ)^(m+3) * (4 * geom (m+3) (3/4) + 3*(3^128+1) * C)
    0 ≤ A ∧ ∀ t : ℕ, 1 ≤ t → (t : ℝ)^m * err t ≤ A * (2 : ℝ)^t := by
  dsimp only
  let B := geom (m+3) (3/4)
  obtain ⟨hC,hf⟩ := hc
  obtain ⟨hB,hb⟩ := geom_bound (m+3) (by norm_num : (0:ℝ) < 3/4) (by norm_num)
  change 0 ≤ C at hC
  change 0 ≤ B at hB
  let A := (128:ℝ)^(m+3) * (4*B + 3*(3^128+1)*C)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨hA,?_⟩
  intro t _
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
            _ = (128:ℝ)^(m+3) * (3*(3^128+1)*C) * U * 2^(a+b) := by ring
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

theorem joint_bound (m : ℕ) :
    0 ≤ jointCost m ∧ ∀ t : ℕ, 1 ≤ t →
      (t : ℝ)^m * err t ≤ jointCost m * (2 : ℝ)^t := by
  exact joint_bound_from m (coeffCost (m+3)) (coeff_bound (m+3))

end CollatzDeltaOne.Positive.Effective
end
