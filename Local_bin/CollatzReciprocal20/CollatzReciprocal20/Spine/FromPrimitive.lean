import CollatzReciprocal20.Spine.Slices
import CollatzReciprocal20.Spine.Reduced

/-! Sum the level estimates and absorb three powers of the word length. -/

set_option maxHeartbeats 8000000
namespace CollatzRS20
open Finset

private theorem triangle_bound (t : ℕ) (f : ℕ → ℕ → ℝ)
    (L M : ℝ) (hM : 0 ≤ M) (hf : ∀ h i : ℕ, i ≤ h → L * f h i ≤ M) :
    L * (∑ h ∈ range (t+1), ∑ i ∈ range (h+1), f h i) ≤
      ((t : ℝ)+1)^2 * M := by
  rw [mul_sum]
  calc
    _ ≤ ∑ _h ∈ range (t+1), ((t : ℝ)+1)*M := by
      refine sum_le_sum ?_
      intro h hh
      rw [mul_sum]
      calc
        _ ≤ ∑ _i ∈ range (h+1), M :=
          sum_le_sum (fun i hi => hf h i (Nat.le_of_lt_succ (mem_range.mp hi)))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, card_range]
          apply mul_le_mul_of_nonneg_right _ hM
          exact_mod_cast (show h+1 ≤ t+1 from Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hh)))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]; ring

private theorem three_powers {A t : ℕ} {K X : ℝ} (ht : 1 ≤ t) (hK : 0 ≤ K)
    (hx : (t : ℝ)^(A+3) * X ≤ ((t : ℝ)+1)^2 * (K * ((t : ℝ)+2) * 2^t)) :
    (t : ℝ)^A * X ≤ (12*K) * 2^t := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : ((t : ℝ)+1)^2 ≤ (2*t : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : (t : ℝ)+2 ≤ 3*t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ)^3 by positivity)
  calc
    _ = (t : ℝ)^(A+3) * X := by rw [pow_add]; ring
    _ ≤ _ := hx
    _ ≤ (2*t : ℝ)^2 * (K * (3*t) * 2^t) :=
      mul_le_mul h1
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

/-- BXM (29) at one exponent suffices for (28). -/
theorem bxm28_of_primitive (A : ℕ) (h : PrimitiveBound (A+3)) : BXM28 A := by
  obtain ⟨K,hK,hs⟩ := slices_of_primitive h
  obtain ⟨C,hC⟩ := exists_nat_gt (12*K)
  refine ⟨C,54,?_⟩
  intro t ht
  let m := 9*t/10
  let n := t-m
  have he : m+n = t := by dsimp [n,m]; omega
  have hm : m = 9*(m+n)/10 := by rw [he]
  have hb := triangle_bound (m+n) (sliceError m n) (((m+n : ℕ) : ℝ)^(A+3)) (K * (((m+n : ℕ) : ℝ)+2) * 2^(m+n)) (by positivity)
    (hs m n (by omega) hm)
  have hc := (mul_le_mul_of_nonneg_left (variation_le_slices m n)
    (show 0 ≤ ((m+n : ℕ) : ℝ)^(A+3) by positivity)).trans hb
  rw [he] at hc
  have hd := three_powers (A := A) (by omega : 1 ≤ t) hK hc
  have hy : (t : ℝ)^A * (offsetVariation t : ℝ) ≤ (C : ℝ) * (3 * 2^t) := by
    refine hd.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) C]) (by positivity)
  exact_mod_cast hy

theorem bxm28_of_reduced (A : ℕ) (h : ReducedStep (A+3)) : BXM28 A :=
  bxm28_of_primitive A (primitive_of_reduced h)

end CollatzRS20
