import FRONTIER_PRIME.UniformChebotarev.ErrorScale
import FRONTIER_PRIME.UniformChebotarev.Identities
import FRONTIER_PRIME.UniformChebotarev.KernelWeight

/-! The even real samples bound every finite sum of absolute kernel
values. In particular no independent zero-counting constant is needed. -/

namespace FrontierPrime.UC
open ES TheEndOfRH
set_option autoImplicit false

variable {m n v : ℕ} {F : DedekindContinuation (KField m n)}

private theorem poisson_finite (h : AxisIdentity F)
    (hRH : DedekindFieldRH (KField m n)) (hv : 2 ≤ v)
    (S : Finset (ZeroIndex F)) (j : ℕ) (hj : j ∈ Finset.Icc 1 v) :
    ∑ i ∈ S, poisson j (zeroValue F i) ≤
      4 * (logDiscK m n + (degreeK m n : ℝ) * Real.log (2 * (v : ℝ))) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  obtain ⟨E,hE,hZ⟩ := h j hl
  have he : 0 ≤ E := by
    simpa using sum_le_hasSum (∅ : Finset ℕ) (fun q _ => eulerTerm_nonneg m n j q) hE
  have hp (i : ZeroIndex F) : 0 ≤ poisson j (zeroValue F i) := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hl
    unfold poisson
    rw [zero_on_line F hRH i]
    exact div_nonneg (by linarith) (by positivity)
  exact (sum_le_hasSum S (fun i _ => hp i) hZ).trans
    ((sub_le_self _ he).trans (axis_le (signature_eq m n) (degree_ge_one m n)
      hv hl hu (logDisc_nonneg m n)))

theorem finite_kernel_bound (h : AxisIdentity F)
    (hRH : DedekindFieldRH (KField m n)) (hv : 2 ≤ v)
    (S : Finset (ZeroIndex F)) :
    ∑ i ∈ S, ‖kernel v (zeroValue F i)‖ ≤ 640 * errorSize m n v := by
  let B := 4 * (logDiscK m n + (degreeK m n : ℝ) * Real.log (2 * (v : ℝ)))
  have hb : 0 ≤ B := by
    have hδ := logDisc_nonneg m n
    have hl := zero_le_one.trans (log_scale hv)
    unfold B
    positivity
  have hp := poisson_sum S (zeroValue F) hv hb (poisson_finite h hRH hv S)
  calc
    _ ≤ ∑ i ∈ S, 80 * Real.sqrt (v : ℝ) *
        (∑ j ∈ Finset.Icc 1 v, poisson j (zeroValue F i) / (j : ℝ)) :=
      Finset.sum_le_sum (fun i _ => kernel_weight hv (zero_on_line F hRH i))
    _ ≤ 80 * Real.sqrt (v : ℝ) * (2 * Real.log (2 * (v : ℝ)) * B) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by unfold B errorSize; ring

/-- Absolute summability is obtained from the positive samples alone. -/
theorem kernel_summable (h : AxisIdentity F)
    (hRH : DedekindFieldRH (KField m n)) (hv : 2 ≤ v) :
    Summable (fun i : ZeroIndex F => kernel v (zeroValue F i)) :=
  (summable_of_sum_le (f := fun i : ZeroIndex F => ‖kernel v (zeroValue F i)‖)
    (fun i => norm_nonneg _)
    (finite_kernel_bound h hRH hv)).of_norm

theorem zero_term_bound (h : AxisIdentity F) (hu : UnitIdentity F)
    (hRH : DedekindFieldRH (KField m n)) (hv : 2 ≤ v) :
    |(v : ℝ) - 1 - arch (rCount m n) (cCount m n) v - psi m n v| ≤
      640 * errorSize m n v := by
  have hs : Summable (fun i : ZeroIndex F => ‖kernel v (zeroValue F i)‖) :=
    summable_of_sum_le (f := fun i : ZeroIndex F => ‖kernel v (zeroValue F i)‖)
      (fun i => norm_nonneg _) (finite_kernel_bound h hRH hv)
  have he := (hu v hv).norm_le_of_bounded hs.hasSum
    (fun i => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
  rw [Real.norm_eq_abs] at he
  exact he.trans (hs.tsum_le_of_sum_le (finite_kernel_bound h hRH hv))

end FrontierPrime.UC
