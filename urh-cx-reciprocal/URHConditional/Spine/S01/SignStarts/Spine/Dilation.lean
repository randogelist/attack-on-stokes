import URHConditional.Spine.S01.SignStarts.Spine.Core

/-!
The moment is twice the integral of a polynomial square with weight x^(10-k).
The powers in the dilated coefficient vector let us compare two interval
integrals directly after expanding the finite sums.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace URHConditional.S01Core.SignStarts
open MeasureTheory

variable {m : ℕ}

def moment (w : Fin m → ℤ) (k : ℕ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, (2 : ℝ) * (w i : ℝ) * (w j : ℝ) /
    (11 - (k : ℝ) + (i.val : ℝ) + (j.val : ℝ))

theorem moment_zero (w : Fin m → ℤ) : moment w 0 = mass w := by
  unfold moment mass formR
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.cast_zero, sub_zero]
  ring

def qForm (v : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, 2 * v i * v j /
    (11 - (k : ℝ) + (i.val : ℝ) + (j.val : ℝ))

def density (v : Fin m → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  2 * x^(10-k) * (∑ i : Fin m, v i * x^i.val)^2

theorem density_int (v : Fin m → ℝ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (density v k) volume a b := by
  apply Continuous.intervalIntegrable
  unfold density
  fun_prop

private theorem integral_expansion (v : Fin m → ℝ) (k : ℕ) (hk : k ≤ 10) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, density v k t) =
      ∑ i : Fin m, ∑ j : Fin m, 2 * v i * v j * x^(10-k+i.val+j.val+1) /
        (11 - (k : ℝ) + (i.val : ℝ) + (j.val : ℝ)) := by
  let f (i j : Fin m) (t : ℝ) := (2 * v i * v j) * t^(10-k+i.val+j.val)
  have he : density v k = (fun t => ∑ i, ∑ j, f i j t) := by
    funext t
    unfold density
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [pow_add t (10-k+i.val), pow_add t (10-k)]
    ring
  have hI : ∀ i ∈ Finset.univ, IntervalIntegrable (fun t : ℝ => ∑ j, f i j t)
      volume 0 x := by
    intro i _
    apply Continuous.intervalIntegrable
    dsimp only [f]
    fun_prop
  rw [he, intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun i t => ∑ j, f i j t) hI]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hJ : ∀ j ∈ Finset.univ, IntervalIntegrable (f i j) volume 0 x := by
    intro j _
    apply Continuous.intervalIntegrable
    dsimp only [f]
    fun_prop
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := f i) hJ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have den : (↑(10-k+i.val+j.val) : ℝ) + 1 =
      11 - (k : ℝ) + (i.val : ℝ) + (j.val : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hk]
    norm_num <;> ring
  dsimp only [f]
  rw [intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, den]
  ring

theorem integral_one (v : Fin m → ℝ) (k : ℕ) (hk : k ≤ 10) :
    (∫ t in (0 : ℝ)..1, density v k t) = qForm v k := by
  rw [integral_expansion v k hk]
  simp only [one_pow, mul_one, qForm]

private theorem q_nonneg (v : Fin m → ℝ) : 0 ≤ qForm v 0 := by
  rw [← integral_one v 0 (by decide)]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  unfold density
  positivity

private theorem q_compare (v : Fin m → ℝ) (k : ℕ) (hk : k ≤ 10) :
    qForm v 0 ≤ qForm v k := by
  rw [← integral_one v 0 (by decide), ← integral_one v k hk]
  refine intervalIntegral.integral_mono_on (by norm_num) (density_int v 0 0 1)
    (density_int v k 0 1) ?_
  intro t ht
  unfold density
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht.1 ht.2 (show 10-k ≤ 10-0 by omega))
    (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg _)

private def dilate (v : Fin m → ℝ) (d : ℝ) (i : Fin m) : ℝ := v i * d^(6+i.val)

private theorem dilation_identity (v : Fin m → ℝ) (k : ℕ) (hk : k ≤ 10) (d : ℝ) :
    qForm (dilate v d) k = d^(k+1) * (∫ t in (0 : ℝ)..d, density v k t) := by
  rw [integral_expansion v k hk]
  unfold qForm
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have eq : d^(6+i.val) * d^(6+j.val) = d^(k+1) * d^(10-k+i.val+j.val+1) := by
    rw [← pow_add, ← pow_add]
    congr 1 <;> omega
  calc
    _ = 2 * v i * v j * (d^(6+i.val) * d^(6+j.val)) /
        (11 - (k : ℝ) + (i.val : ℝ) + (j.val : ℝ)) := by
          unfold dilate
          ring
    _ = _ := by rw [eq]; ring

private theorem dilate_le (v : Fin m → ℝ) (k : ℕ) (hk : k ≤ 10)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    qForm (dilate v d) 0 ≤ d^(k+1) * qForm v k := by
  refine (q_compare (dilate v d) k hk).trans ?_
  rw [dilation_identity v k hk d, ← integral_one v k hk]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd _)
  have hp : 0 ≤ ∫ t in d..(1 : ℝ), density v k t := by
    apply intervalIntegral.integral_nonneg hd1
    intro t ht
    have ht0 := hd.trans ht.1
    unfold density
    positivity
  exact (le_add_of_nonneg_right hp).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals
      (density_int v k 0 d) (density_int v k d 1))

private def intVec (w : Fin m → ℤ) (i : Fin m) : ℝ := w i

private theorem cross (w : Fin m → ℤ) (d t : ℝ) :
    qForm (fun i => t * (w i : ℝ) + dilate (intVec w) d i) 0 =
      t^2 * mass w + 2 * t * formR (fun i => d^(6+i)) w + qForm (dilate (intVec w) d) 0 := by
  rw [← moment_zero]
  unfold qForm moment formR
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [intVec, dilate, Nat.cast_zero, sub_zero]
  ring

private theorem quadratic (a b c L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hb : b ≤ L^2 * a) (q : ∀ t : ℝ, 0 ≤ t^2 * a + 2 * t * c + b) :
    |c| ≤ L * a := by
  by_cases hz : a = 0
  · have hq := q (-c)
    rw [hz] at hq hb ⊢
    have hs : c^2 = 0 := le_antisymm (by nlinarith only [hq, hb]) (sq_nonneg _)
    have hx : c = 0 := sq_eq_zero_iff.mp hs
    simp [hx]
  · have hprod := mul_nonneg ha (q (-c/a))
    have eq : a * ((-c/a)^2 * a + 2 * (-c/a) * c + b) = b * a - c^2 := by
      field_simp <;> ring
    rw [eq] at hprod
    have res : c^2 ≤ (L*a)^2 := calc
      _ ≤ b * a := sub_nonneg.mp hprod
      _ ≤ L^2 * a * a := mul_le_mul_of_nonneg_right hb ha
      _ = _ := by ring
    have h' : |c| ≤ |L*a| := sq_le_sq.mp res
    rwa [abs_of_nonneg (mul_nonneg hL ha)] at h'

private theorem dilation_bound (w : Fin m → ℤ) (k : ℕ) (hk : k ≤ 10)
    (C : ℝ) (hB : 0 ≤ mass w) (hm : moment w k ≤ C^2 * mass w)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (L : ℝ) (hL : 0 ≤ L)
    (hscale : L^2 = d^(k+1) * C^2) :
    |formR (fun i => d^(6+i)) w| ≤ L * mass w := by
  refine quadratic (mass w) (qForm (dilate (intVec w) d) 0)
    (formR (fun i => d^(6+i)) w) L hB hL ?_ ?_
  · rw [hscale, mul_assoc]
    exact (dilate_le (intVec w) k hk d hd hd1).trans
      (mul_le_mul_of_nonneg_left hm (pow_nonneg hd _))
  · intro t
    rw [← cross w d t]
    exact q_nonneg _

theorem power_bound (w : Fin m → ℤ) (k r : ℕ) (hk : k ≤ 10) (hr : 2 ≤ r)
    (C : ℝ) (hc : 0 ≤ C) (hB : 0 ≤ mass w) (hm : moment w k ≤ C^2 * mass w) :
    |formR (powerRow r) w| ≤ (C / (Real.sqrt r)^(k+1)) * mass w := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrow : powerRow r = fun i => ((r : ℝ)⁻¹)^(6+i) := by
    funext i
    simp only [powerRow, one_div, inv_pow]
  rw [hrow]
  refine dilation_bound w k hk C hB hm (r : ℝ)⁻¹ (by positivity)
    (inv_le_one_of_one_le₀ hr') (C / (Real.sqrt r)^(k+1)) (by positivity) ?_
  rw [div_pow, ← pow_mul, Nat.mul_comm (k+1) 2, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg r), inv_pow, div_eq_mul_inv, mul_comm]

theorem integrand_bound (w : Fin m → ℤ) (k : ℕ) (hk₁ : 2 ≤ k) (hk₂ : k ≤ 10)
    (C : ℝ) (hc : 0 ≤ C) (hB : 0 ≤ mass w) (hm : moment w k ≤ C^2 * mass w)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    |formR (fun i => 2 * t^(9+2*i)) w| ≤ 2 / t^2 * mass w ∧
    |formR (fun i => 2 * t^(9+2*i)) w| ≤ (2 * C * t^(k-2)) * mass w := by
  have hd1 : t^2 ≤ 1 := pow_le_one₀ ht.le ht'
  have row : (fun i : ℕ => 2 * t^(9+2*i)) =
      (fun i : ℕ => (2 / t^3) * (t^2)^(6+i)) := by
    funext i
    have he : (t^2)^(6+i) = t^3 * t^(9+2*i) := by
      rw [← pow_mul, ← pow_add]
      congr 1 <;> omega
    rw [he]
    field_simp <;> ring
  have base : moment w 0 ≤ (1 : ℝ)^2 * mass w := by simp [moment_zero]
  have low := dilation_bound w 0 (by decide) 1 hB base (t^2) (sq_nonneg _) hd1 t ht.le
    (by ring)
  have high := dilation_bound w k hk₂ C hB hm (t^2) (sq_nonneg _) hd1
    (C * t^(k+1)) (by positivity) (by rw [mul_pow, ← pow_mul, Nat.mul_comm (k+1) 2,
      pow_mul, mul_comm])
  rw [row, form_scale, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / t^3)]
  constructor
  · refine (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2 / t^3)).trans_eq ?_
    field_simp <;> ring
  · refine (mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ 2 / t^3)).trans_eq ?_
    have he : t^(k+1) = t^3 * t^(k-2) := by
      rw [← pow_add]
      congr 1 <;> omega
    rw [he]
    field_simp <;> ring

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.moment_zero
#print axioms URHConditional.S01Core.SignStarts.power_bound
#print axioms URHConditional.S01Core.SignStarts.integrand_bound
