import CollatzPrefixCount.Spine.Branch
import CollatzPrefixCount.Spine.Lift
import CollatzPrefixCount.Spine.Short

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ConditionalClosure.Reciprocal20
open Real

/-- An arithmetic estimate on words of a single finite length. For fixed
t,Z only the values of p on the finite image of [1,Z] are inspected. -/
def TernaryMix (m : ℕ) (D : ℝ) : Prop :=
  ∀ t Z : ℕ, 4 ^ t ≤ Z → Z ≤ 2 * 9^(t+1) → ∀ p : ℕ → Prop,
    3 * (prefixCount (fun n => marked t p n ∧ n % 3 = 2) Z : ℝ) ≤
      (prefixCount (marked t p) Z : ℝ) + D * Z / ((t : ℝ) + 1)^m

theorem odd_count_bound {m : ℕ} {D : ℝ} (hm : TernaryMix m D)
    (Y t Z : ℕ) (hZ : 4^t ≤ Z) (hU : Z ≤ 2 * 9^(t+1)) :
    3 * (oddImageCount Y Z : ℝ) ≤ (prefixCount (OrbitTail Y) Z : ℝ) +
      (Y : ℝ) * 2^t + D * Z / ((t : ℝ)+1)^m := by
  have hr : (oddImageCount Y Z : ℝ) ≤
      (prefixCount (fun n => marked t (OrbitTail Y) n ∧ n % 3 = 2) Z : ℝ) :=
    Nat.cast_le.mpr (marked_residue Y t Z)
  have hc : (prefixCount (marked t (OrbitTail Y)) Z : ℝ) ≤
      (prefixCount (OrbitTail Y) Z : ℝ) + (Y : ℝ) * 2^t := by
    exact_mod_cast marked_upper Y t Z
  exact (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 3)).trans
    ((hm t Z hZ hU (OrbitTail Y)).trans (add_le_add hc le_rfl))

def expConstant (n : ℕ) : ℝ := 2^n * (Nat.factorial n : ℝ)

theorem expConstant_pos (n : ℕ) : 0 < expConstant n :=
  mul_pos (pow_pos (by norm_num) n) (Nat.cast_pos.mpr (Nat.factorial_pos n))

theorem poly_exp (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v^n ≤ expConstant n * exp (v/2) := by
  have hf : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hv2 : 0 ≤ v / 2 := div_nonneg hv (by norm_num)
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (v / 2) hv2 n)
  calc
    v^n = 2^n * (v / 2)^n := by rw [← mul_pow, show 2 * (v/2) = v by ring]
    _ ≤ 2^n * (exp (v/2) * (Nat.factorial n : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by unfold expConstant; ring

theorem mark_cost (r m t : ℕ) {v : ℝ} {Y : ℕ} (hv : 1 ≤ v)
    (hy : (Y : ℝ) ≤ v^r) (ht : (2 : ℝ)^t ≤ exp (v/2)) :
    ((Y : ℝ) * 2^t + 3) * v^m ≤ 4 * expConstant (r+m) * exp v := by
  have h1 : 1 ≤ v^r * exp (v/2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hv) (Real.one_le_exp (by linarith))
  have hs : (Y : ℝ) * 2^t + 3 ≤ 4 * (v^r * exp (v/2)) := by
    have hh := mul_le_mul hy ht (by positivity) (pow_nonneg (zero_le_one.trans hv) r)
    linarith only [h1, hh]
  calc
    _ ≤ 4 * (v^r * exp (v/2)) * v^m :=
      mul_le_mul_of_nonneg_right hs (pow_nonneg (zero_le_one.trans hv) _)
    _ = v^(r+m) * (4 * exp (v/2)) := by rw [pow_add]; ring
    _ ≤ expConstant (r+m) * exp (v/2) * (4 * exp (v/2)) :=
      mul_le_mul_of_nonneg_right (poly_exp _ (zero_le_one.trans hv)) (by positivity)
    _ = _ := by
      have hh : exp v = exp (v/2) * exp (v/2) := by
        rw [← Real.exp_add, add_halves]
      rw [hh]
      ring

theorem mix_cost (m t Z : ℕ) {D v : ℝ} (hD : 0 ≤ D) (hv : 0 ≤ v)
    (ht : v ≤ 2 * ((t : ℝ) + 1)) (hZ : (Z : ℝ) ≤ 2 * exp v) :
    D * Z / ((t : ℝ) + 1)^m * v^m ≤ (D * 2 * 2^m) * exp v := by
  have hp : 0 < ((t : ℝ) + 1)^m := by positivity
  calc
    _ ≤ D * Z / ((t : ℝ) + 1)^m * (2 * ((t : ℝ)+1))^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv ht m) (by positivity)
    _ = D * Z * 2^m := by
      rw [mul_pow, mul_comm ((2 : ℝ)^m), ← mul_assoc, div_mul_cancel₀ _ hp.ne']
    _ ≤ D * (2 * exp v) * 2^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hD) (by positivity)
    _ = _ := by ring

/-- Choosing t = floor(v/2) leaves enough room for both the lift
comparison and the omitted starts below Y times 2^t. -/
theorem lift_cutoff (v : ℝ) (hv : 0 ≤ v) :
    ∃ t : ℕ, 4^t ≤ ⌊3 * exp v / 2⌋₊ ∧ (2 : ℝ)^t ≤ exp (v/2) ∧
        v ≤ 2 * ((t : ℝ)+1) := by
  let t := ⌊v / 2⌋₊
  have hlo : (t : ℝ) ≤ v/2 := Nat.floor_le (div_nonneg hv (by norm_num))
  have hhi : v/2 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : (2 : ℝ)^t ≤ exp (v/2) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    have hlog : log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg t) hlog).trans hlo
  refine ⟨t, ?_, ht, by linarith⟩
  apply Nat.le_floor
  push_cast
  calc
    (4 : ℝ)^t = ((2 : ℝ)^t)^2 := by rw [← pow_mul, Nat.mul_comm t 2, pow_mul]; norm_num
    _ ≤ (exp (v/2))^2 := pow_le_pow_left₀ (by positivity) ht 2
    _ = exp v := by rw [sq, ← Real.exp_add, add_halves]
    _ ≤ _ := by linarith only [Real.exp_pos v]

theorem upper_cutoff (v : ℝ) (t : ℕ) (ht : v ≤ 2 * ((t : ℝ) + 1)) :
    ⌊3 * exp v / 2⌋₊ ≤ 2 * 9^(t+1) := by
  have he : exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1]
  have hu : exp v ≤ (9 : ℝ) ^ (t+1) := by
    refine (Real.exp_le_exp.mpr ht).trans ?_
    rw [show 2 * ((t : ℝ) + 1) = ((t+1 : ℕ) : ℝ) * 2 by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _
  have hr : (⌊3 * exp v / 2⌋₊ : ℝ) ≤ 2 * (9 : ℝ) ^ (t+1) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    linarith only [Real.exp_pos v, hu]
  exact_mod_cast hr

end ConditionalClosure.Reciprocal20
end
