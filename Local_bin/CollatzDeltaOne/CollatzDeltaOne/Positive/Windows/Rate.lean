import CollatzDeltaOne.Positive.Trimmed.Bound

/-!
Recompute the variation estimate above the energy threshold. Only
50 suffix terms occur in the cap. Above the cutoff t+1 is at most
101 times the free length. These two factors enter with different powers.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Rate
open CollatzUniformPrefixBound Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem linear_cap {a t : ℕ} (h : a ≤ t) :
    cap a ≤ ((3:ℝ)^3+1)*50*((t:ℝ)+1) := by
  have hp : ((min a 50 : ℕ):ℝ) ≤ 50 := by
    exact_mod_cast ((min_le_right a 50).trans (by decide : (50:ℕ) ≤ 50))
  have he : ((min a 50 : ℕ):ℝ)*3^3 + 1 ≤ ((3:ℝ)^3+1)*50 := by
    rw [add_mul, mul_comm ((3:ℝ)^3), one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hp (by positivity)) (by norm_num)
  unfold cap
  rw [mul_comm]
  exact mul_le_mul he (add_le_add (Nat.cast_le.mpr h) le_rfl) (by positivity) (by positivity)

private theorem scale (s : ℕ) {D x d c v E A : ℝ} (hD : 0 < D) (hd : D ≤ d) (hx : 0 < x)
    (ht : x ≤ 101*d) (hc : 0 ≤ c) (hv : v ≤ c*50*x) (he : 0 ≤ E)
    (h : d^(s+3) * E ≤ A) : v*E ≤ (c*50*101^3) * A / D^s / x^2 := by
  have hd0 : 0 < d := hD.trans_le hd
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ ≤ c*50*x*E*x^2*D^s := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv he) (by positivity))
      (by positivity)
    _ = c*50*E * x^3 * D^s := by ring
    _ ≤ c*50*E * (101*d)^3 * d^s :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le ht 3) (by positivity))
        (pow_le_pow_left₀ hD.le hd s) (by positivity) (by positivity)
    _ = (c*50*101^3) * (d^(s+3) * E) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Keep the original normalization for existing exact cutoff statements. -/
def constant : ℝ := ((3:ℝ)^40+1)*50*101^3

def reduced : ℝ := ((3:ℝ)^3+1)*50*101^3

/-- For discrepancy of order s+3 the summable tail retains s powers. -/
def tailCostAt (s : ℕ) (D : ℕ) (A B : ℝ) : ℝ :=
  (constant*A + constant*B) / (D:ℝ)^s

theorem linear_rate_with (s : ℕ) (c : ℝ) (hc : (3:ℝ)^3+1 ≤ c) {D : ℕ} (hD : 500 ≤ D) {A B : ℝ}
    (herr : ∀ t : ℕ, D ≤ t → (t : ℝ)^(s+3) * err t ≤ A * (2 : ℝ)^t)
    (hgeom : ∀ n : ℕ, ((n:ℝ)+1)^(s+3) * (99/100:ℝ)^n ≤ B) :
    ∀ t ≥ 100*D, ∀ y : ℕ,
    value t y ≤ value (t+1) y + ((c*50*101^3*A + c*50*101^3*B) / (D:ℝ)^s) / ((t:ℝ)+1)^2 := by
  intro t ht y
  let d := t/100
  let m := t-d
  let p := m-d
  have h₀ : 50000 ≤ t := by omega
  have hd : D ≤ d := by unfold d; omega
  have hd' : (D:ℝ) ≤ d := Nat.cast_le.mpr hd
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  have htd : (t:ℝ)+1 ≤ 101*(d:ℝ) := by
    exact_mod_cast (show t+1 ≤ 101*d by unfold d; omega)
  have hE : 0 ≤ err d := by
    unfold err
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have he : (d:ℝ)^(s+3) * (err d / 2^d) ≤ A := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (2:ℝ)^d)]
    exact herr d hd
  have hg : (d:ℝ)^(s+3) * (99/100:ℝ)^(d+1) ≤ B := by
    refine le_trans ?_ (hgeom (d+1))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    rw [Nat.cast_succ]
    linarith
  have hm : m ≤ t := Nat.sub_le _ _
  have hpt : p ≤ t := (Nat.sub_le m d).trans hm
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  have cap_le (a : ℕ) (ha : a ≤ t) : cap a ≤ c*50*((t:ℝ)+1) :=
    (linear_cap ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
  have h₁ := scale s hp hd' (by positivity : 0 < (t:ℝ)+1) htd (by positivity)
    (cap_le m hm) (div_nonneg hE (by positivity)) he
  have h₂ := scale s hp hd' (by positivity : 0 < (t:ℝ)+1) htd (by positivity)
    (cap_le p hpt) (by positivity) hg
  rw [← mul_div_assoc] at h₁
  rw [add_div, add_div]
  exact (two_changes t y d m p h₀ rfl rfl rfl).trans
    (add_le_add le_rfl (add_le_add h₁ h₂))

theorem linear_rate_from (s : ℕ) {D : ℕ} (hD : 500 ≤ D) {A B : ℝ}
    (herr : ∀ t : ℕ, D ≤ t → (t : ℝ)^(s+3) * err t ≤ A * (2 : ℝ)^t)
    (hgeom : ∀ n : ℕ, ((n:ℝ)+1)^(s+3) * (99/100:ℝ)^n ≤ B) :
    ∀ t ≥ 100*D, ∀ y : ℕ,
    value t y ≤ value (t+1) y + tailCostAt s D A B / ((t:ℝ)+1)^2 := by
  exact linear_rate_with s ((3:ℝ)^40+1) (by norm_num) hD herr hgeom

theorem linear_rate_at (s : ℕ) {D : ℕ} (hD : 500 ≤ D) (hlarge : 3^128 ≤ D) {A B : ℝ}
    (herr : ∀ t : ℕ, 3^128 ≤ t → (t : ℝ)^(s+3) * err t ≤ A * (2 : ℝ)^t)
    (hgeom : ∀ n : ℕ, ((n:ℝ)+1)^(s+3) * (99/100:ℝ)^n ≤ B) :
    ∀ t ≥ 100*D, ∀ y : ℕ,
    value t y ≤ value (t+1) y + tailCostAt s D A B / ((t:ℝ)+1)^2 := by
  exact linear_rate_from s hD (fun t ht => herr t (hlarge.trans ht)) hgeom

end CollatzDeltaOne.Positive.Windows.Rate
end
