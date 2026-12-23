import Mathlib

/-! Reconstruction at one Euler factor. The coefficient index starts at one.
The first natural argument of iterateTrace is recursion fuel. -/
set_option autoImplicit false
noncomputable section
namespace FRONTIER10B.C01
open PowerSeries

def iterateTrace (c : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, k + 1 =>
      ((k : ℂ) + 1) * c (k+1) +
        ∑ j ∈ Finset.range k, c (j+1) * iterateTrace c f (k-j)

def traceAt (c : ℕ → ℂ) (k : ℕ) : ℂ := iterateTrace c k k

def signedCoeff (D : PowerSeries ℂ) (j : ℕ) : ℂ := -coeff j D

/-- D times the logarithmic derivative series is -X D'. -/
theorem step {D T : PowerSeries ℂ}
    (hD : coeff 0 D = 1) (hT : coeff 0 T = 0)
    (h : D * T = -(X * derivative ℂ D)) (k : ℕ) :
    coeff (k+1) T = ((k : ℂ)+1) * signedCoeff D (k+1) +
      ∑ j ∈ Finset.range k, signedCoeff D (j+1) * coeff (k-j) T := by
  have he := congrArg (coeff (k+1)) h
  -- Extract the constant term of D before converting the remaining sum.
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      map_neg, coeff_succ_X_mul, coeff_derivative] at he
  simp only [Nat.sub_self, hT, hD, mul_zero, one_mul, add_zero] at he
  simp only [signedCoeff, neg_mul, Finset.sum_neg_distrib]
  linear_combination he

theorem iterateTrace_eq {D T : PowerSeries ℂ}
    (hD : coeff 0 D = 1) (hT : coeff 0 T = 0)
    (h : D * T = -(X * derivative ℂ D)) (f k : ℕ) (hk : k ≤ f) :
    iterateTrace (signedCoeff D) f k = coeff k T := by
  induction f generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [iterateTrace, hT]
  | succ f ih =>
    cases k with
    | zero => simp [iterateTrace, hT]
    | succ k =>
      rw [iterateTrace, step hD hT h k]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [ih (k-j) (by omega)]

/-- Product-rule calculation adapted from URH_WX01_Local, section Series. -/
def ray (b : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n = 0 then 0 else b ^ n

private theorem ray_identity (b : ℂ) :
    (1 - C b * X) * ray b = -(X * derivative ℂ (1 - C b * X)) := by
  have hd : derivative ℂ (1 - C b * X) = -C b := by
    rw [map_sub, PowerSeries.derivative_one, (derivative ℂ).leibniz]
    simp only [smul_eq_mul, derivative_X, derivative_C, mul_zero, mul_one, add_zero, zero_sub]
  have he : (1 - C b * X) * ray b = C b * X := by
    apply PowerSeries.ext
    intro n
    rw [sub_mul, one_mul, mul_assoc, map_sub]
    simp only [coeff_C_mul]
    cases n with
    | zero => simp [ray, coeff_mk]
    | succ n =>
      rw [coeff_succ_X_mul]
      cases n with
      | zero => simp [ray, coeff_mk]
      | succ n => simp [ray, coeff_X, pow_succ', coeff_mk]
  rw [he, hd]
  ring

theorem product_identity {d : ℕ} (a : Fin d → ℂ) (s : Finset (Fin d)) :
    (∏ i ∈ s, (1 - C (a i) * X)) * (∑ i ∈ s, ray (a i)) =
      -(X * derivative ℂ (∏ i ∈ s, (1 - C (a i) * X))) := by
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.derivative_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, (derivative ℂ).leibniz]
    simp only [smul_eq_mul]
    linear_combination
      (∏ j ∈ s, (1 - C (a j) * X)) * ray_identity (a i) +
      (1 - C (a i) * X) * ih

/-- Reconstruction only reads the coefficients of D. The factorization
identifies the resulting answer with the actual traces. -/
theorem traceAt_eq {d : ℕ} (a : Fin d → ℂ) (D : PowerSeries ℂ)
    (hD : coeff 0 D = 1)
    (hd : D = ∏ i, (1 - C (a i) * X)) {k : ℕ} (hk : 0 < k) :
    traceAt (signedCoeff D) k = ∑ i, a i ^ k := by
  subst D
  have ht : coeff 0 (∑ i, ray (a i)) = 0 := by simp [map_sum, ray, coeff_mk]
  unfold traceAt
  rw [iterateTrace_eq hD ht (product_identity a Finset.univ) k k le_rfl]
  simp [map_sum, ray, coeff_mk, hk.ne']

theorem primePower {d : ℕ} (p : ℕ) (a : Fin d → ℂ) (D : PowerSeries ℂ)
    (hD : coeff 0 D = 1) (hd : D = ∏ i, (1 - C (a i) * X))
    {k : ℕ} (hk : 0 < k) :
    Real.log (p : ℝ) * (traceAt (signedCoeff D) k).re =
      Real.log (p : ℝ) * (∑ i, a i ^ k).re := by
  rw [traceAt_eq a D hD hd hk]

/-- For a reciprocal U the trace series is constructed without choosing
a list of local roots. -/
def logTrace (D U : PowerSeries ℂ) : PowerSeries ℂ := -(X * derivative ℂ D) * U

private theorem logTrace_zero (D U : PowerSeries ℂ) :
    coeff 0 (logTrace D U) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [logTrace]

private theorem logTrace_mul {D U : PowerSeries ℂ} (hu : D * U = 1) :
    D * logTrace D U = -(X * derivative ℂ D) := by
  rw [logTrace, mul_left_comm, hu, mul_one]

theorem trace_of_reciprocal {D U : PowerSeries ℂ}
    (hd : coeff 0 D = 1) (hu : D * U = 1) (k : ℕ) :
    traceAt (signedCoeff D) k = coeff k (logTrace D U) :=
  iterateTrace_eq hd (logTrace_zero D U) (logTrace_mul hu) k k le_rfl

/-- Bounded Newton sum. Index j in range (min d k) stands for j+1.
The padding assumption only concerns the reciprocal denominator. -/
theorem recurrence {D U : PowerSeries ℂ} {d : ℕ}
    (hd : coeff 0 D = 1) (hu : D * U = 1)
    (pad : ∀ j, d < j → coeff j D = 0) (k : ℕ) :
    traceAt (signedCoeff D) (k+1) =
      ((k : ℂ)+1) * signedCoeff D (k+1) +
        ∑ j ∈ Finset.range (min d k),
          signedCoeff D (j+1) * traceAt (signedCoeff D) (k-j) := by
  rw [trace_of_reciprocal hd hu, step hd (logTrace_zero D U) (logTrace_mul hu)]
  simp only [trace_of_reciprocal hd hu]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono (min_le_right d k))
  intro j hj hnot
  rw [Finset.mem_range] at hj hnot
  have h : d < j + 1 := by omega
  rw [signedCoeff, pad _ h, neg_zero, zero_mul]

end FRONTIER10B.C01
end
