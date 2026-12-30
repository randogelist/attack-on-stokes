import CollatzDeltaOne.Positive.LayerFee

/-! The sum of the layer fees saves one power in the joint estimate. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Averaged
open Finset CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def jointCost (m : ℕ) (C : ℝ) : ℝ :=
  (128:ℝ)^(m+2) * (4 * Effective.geom (m+2) (3/4) + 3 * C) * (3^64+1)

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

theorem joint_bound (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf' : ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      ((i:ℝ)+1)^(m+2) * coeff h z t i j ≤ C) :
    0 ≤ jointCost m C ∧ ∀ t : ℕ, 1 ≤ t →
      (t : ℝ)^m * err t ≤ jointCost m C * (2 : ℝ)^t := by
  let B := Effective.geom (m+2) (3/4)
  obtain ⟨hB,hb⟩ := Effective.geom_bound (m+2) (by norm_num : (0:ℝ) < 3/4) (by norm_num)
  change 0 ≤ B at hB
  let A := (128:ℝ)^(m+2) * (4*B + 3*C)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨mul_nonneg hA (by positivity),?_⟩
  intro t _
  let n := t/128
  let r := t%128
  have hr : r < 128 := Nat.mod_lt _ (by norm_num)
  have ht' : t = 4*n+(124*n+r) := by unfold n r; omega
  suffices hh : ∀ a b : ℕ, a = 4*n → b = 124*n+r →
      ((a+b:ℕ):ℝ)^m * err (a+b) ≤ A * (3^64+1) * (2:ℝ)^(a+b) by
    rw [ht']
    exact hh _ _ rfl rfl
  intro a b ha hb'
  let U := (a:ℝ)+b+1
  have hu : 0 < U := by unfold U; positivity
  have h1 : 1 ≤ U := by unfold U; linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have hs : a+b+1 ≤ 128*(n+1) := by omega
  have hh (h : ℕ) (_ : h ≤ a+b) (i : ℕ) (hi : i ≤ h) :
      U^(m+2) * defect h (layer a b h i) ≤ (3^64 + fee b (h-i)) * (A * (2:ℝ)^(a+b)) := by
    have hf := fee_nn b (h-i)
    have hp : (1:ℝ) ≤ 3^64 + fee b (h-i) := by linarith only [hf]
    by_cases hcase : i < n ∨ 76*n+r < h
    · have hsmall : defect h (layer a b h i) ≤
          4 * ((3/4:ℝ)^n * 2^(a+b)) := by
        rw [ha,hb']
        exact off_center hi hcase
      refine (mul_le_mul_of_nonneg_left hsmall (pow_nonneg hu.le (m+2))).trans ?_
      calc
        _ = 4 * (U^(m+2) * (3/4:ℝ)^n) * 2^(a+b) := by ring
        _ ≤ 4 * ((128:ℝ)^(m+2) * B) * 2^(a+b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (scale_edge hs (m+2) (hb n)) (by norm_num)) (by positivity)
        _ ≤ _ := by
          refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg hA (by positivity)) hp)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold A
          rw [mul_left_comm (4:ℝ)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · push Not at hcase
      have hd : (3:ℝ)^(h+1) ≤ 3^128 * (2:ℝ)^b := by
        rw [hb']
        exact small_modulus hr hcase.2
      have ht₁ := central_layer (a := a) (k := m+2) hC hi hd
        (fun z hz => hf' h z hz a i (h-i) (by omega))
      calc
        _ ≤ (128:ℝ)^(m+2) * ((i:ℝ)+1)^(m+2) * defect h (layer a b h i) :=
          mul_le_mul_of_nonneg_right (scale_center hs hcase.1 _)
            (sum_nonneg (fun _ _ => abs_nonneg _))
        _ ≤ (128:ℝ)^(m+2) * (3 * (3^64+fee b (h-i)) * C * 2^(a+b)) := by
          rw [mul_assoc ((128:ℝ)^(m+2)) (((i:ℝ)+1)^(m+2)) (defect h (layer a b h i))]
          exact mul_le_mul_of_nonneg_left ht₁ (by positivity)
        _ = (3^64+fee b (h-i)) * ((128:ℝ)^(m+2) * (3*C) * 2^(a+b)) := by ring
        _ ≤ _ := by
          have hz : (128:ℝ)^(m+2) * (3*C) ≤ A :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz
            (by positivity)) (by positivity)
  have hl := weighted_total (a := a) (b := b) (k := m+2)
    (show 0 ≤ A * (2:ℝ)^(a+b) by positivity) hh
  have hnn : 0 ≤ err (a+b) :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  have hle : ((a+b:ℕ):ℝ) ≤ U := by unfold U; push_cast; linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle m) hnn).trans ?_
  refine le_of_mul_le_mul_left ?_ (pow_pos hu 2)
  change U^(m+2)*err (a+b) ≤ U^2*((3^64+1)*(A*2^(a+b))) at hl
  calc
    _ = U^(m+2) * err (a+b) := by rw [pow_add U m 2]; ring
    _ ≤ U^2*((3^64+1)*(A*2^(a+b))) := hl
    _ = _ := by ring

#print axioms joint_bound
end CollatzDeltaOne.Positive.Sharp.Averaged
end
