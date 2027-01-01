import CollatzDeltaOne.Positive.Trimmed.Bound

/-!
The uniform offset bound makes the cap linear. With ninth-order
discrepancy, six powers remain available to reduce the tail constant.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne
open CollatzUniformPrefixBound Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem linear_cap {a t : ℕ} (h : a ≤ t) :
    cap a ≤ ((3:ℝ)^40+1)*200*((t:ℝ)+1) := by
  have hp : ((min a 50 : ℕ):ℝ) ≤ 200 := by
    exact_mod_cast ((min_le_right a 50).trans (by decide : (50:ℕ) ≤ 200))
  have he : ((min a 50 : ℕ):ℝ)*3^3 + 1 ≤ ((3:ℝ)^40+1)*200 := by
    rw [add_mul, mul_comm ((3:ℝ)^40), one_mul]
    exact add_le_add (mul_le_mul hp (by norm_num : (3:ℝ)^3 ≤ 3^40) (by positivity) (by positivity)) (by norm_num)
  unfold cap
  rw [mul_comm]
  exact mul_le_mul he (add_le_add (Nat.cast_le.mpr h) le_rfl) (by positivity) (by positivity)

private theorem scale (s : ℕ) {D x d c v E A : ℝ} (hD : 0 < D) (hd : D ≤ d) (hx : 0 < x)
    (ht : x ≤ 200*d) (hc : 0 ≤ c) (hv : v ≤ c*200*x) (he : 0 ≤ E)
    (h : d^(s+3) * E ≤ A) : v*E ≤ c*200^4 * A / D^s / x^2 := by
  have hd0 : 0 < d := hD.trans_le hd
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ ≤ c*200*x*E*x^2*D^s := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv he) (by positivity))
      (by positivity)
    _ = c*200*E * x^3 * D^s := by ring
    _ ≤ c*200*E * (200*d)^3 * d^s :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le ht 3) (by positivity))
        (pow_le_pow_left₀ hD.le hd s) (by positivity) (by positivity)
    _ = c*200^4 * (d^(s+3) * E) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

def tailCost (D : ℕ) (A B : ℝ) : ℝ :=
  (rateScale*A + rateScale*B) / (D:ℝ)^6

/-- For discrepancy of order s+3 the summable tail retains s powers. -/
def tailCostAt (s : ℕ) (D : ℕ) (A B : ℝ) : ℝ :=
  (rateScale*A + rateScale*B) / (D:ℝ)^s

theorem linear_rate_at (s : ℕ) {D : ℕ} (hD : 500 ≤ D) {A B : ℝ}
    (herr : ∀ t : ℕ, 1 ≤ t → (t : ℝ)^(s+3) * err t ≤ A * (2 : ℝ)^t)
    (hgeom : ∀ n : ℕ, ((n:ℝ)+1)^(s+3) * (99/100:ℝ)^n ≤ B) :
    ∀ t ≥ 100*D, ∀ y : ℕ,
    value t y ≤ value (t+1) y + tailCostAt s D A B / ((t:ℝ)+1)^2 := by
  intro t ht y
  let d := t/100
  let m := t-d
  let p := m-d
  have h₀ : 50000 ≤ t := by omega
  have hd : D ≤ d := by unfold d; omega
  have hd' : (D:ℝ) ≤ d := Nat.cast_le.mpr hd
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  have htd : (t:ℝ)+1 ≤ 200*(d:ℝ) := by
    exact_mod_cast (show t+1 ≤ 200*d by unfold d; omega)
  have hE : 0 ≤ err d := by
    unfold err
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have he : (d:ℝ)^(s+3) * (err d / 2^d) ≤ A := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (2:ℝ)^d)]
    exact herr d (by omega)
  have hg : (d:ℝ)^(s+3) * (99/100:ℝ)^(d+1) ≤ B := by
    refine le_trans ?_ (hgeom (d+1))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    rw [Nat.cast_succ]
    linarith
  have hm : m ≤ t := Nat.sub_le _ _
  have hpt : p ≤ t := (Nat.sub_le m d).trans hm
  have h₁ := scale s hp hd' (by positivity : 0 < (t:ℝ)+1) htd (by positivity)
    (linear_cap hm) (div_nonneg hE (by positivity)) he
  have h₂ := scale s hp hd' (by positivity : 0 < (t:ℝ)+1) htd (by positivity)
    (linear_cap hpt) (by positivity) hg
  rw [← mul_div_assoc] at h₁
  rw [tailCostAt, rateScale_eq, add_div, add_div]
  exact (two_changes t y d m p h₀ rfl rfl rfl).trans
    (add_le_add le_rfl (add_le_add h₁ h₂))

theorem linear_rate {D : ℕ} (hD : 500 ≤ D) {A B : ℝ}
    (herr : ∀ t : ℕ, 1 ≤ t → (t : ℝ)^9 * err t ≤ A * (2 : ℝ)^t)
    (hgeom : ∀ n : ℕ, ((n:ℝ)+1)^9 * (99/100:ℝ)^n ≤ B) :
    ∀ t ≥ 100*D, ∀ y : ℕ,
    value t y ≤ value (t+1) y + tailCost D A B / ((t:ℝ)+1)^2 :=
  linear_rate_at 6 hD herr hgeom

theorem tail_paid {D : ℕ} (hD : 500 ≤ D) {A B : ℝ}
    (hc : rateScale*A + rateScale*B ≤ 25*(D:ℝ)^7) :
    tailCost D A B / ((100*D:ℕ):ℝ) ≤ 3/8 := by
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [tailCost, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  refine hc.trans ?_
  rw [show (3:ℝ)/8*(100*D)*D^6 = (75/2)*(D:ℝ)^7 by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end CollatzDeltaOne.Positive.TowardOne
end
