import FRONTIER_PRIME.UniformChebotarev.Defs

/-!
# A finite Abel summation estimate

Subtract the endpoint weight times the ordinary partial sum. The change
in this difference is a partial sum times a nonnegative drop in the weight.
-/

namespace FrontierPrime.UC
set_option autoImplicit false

private theorem prefix_succ (f : ℕ → ℝ) (t : ℕ) (ht : 2 ≤ t) :
    (∑ q ∈ Finset.Icc 2 t.succ, f q) = f t.succ + ∑ q ∈ Finset.Icc 2 t, f q := by
  have he : Finset.Icc 2 t.succ = insert t.succ (Finset.Icc 2 t) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : t.succ ∉ Finset.Icc 2 t := by simp
  rw [he, Finset.sum_insert hn]

theorem abel_bound (a w : ℕ → ℝ) {v : ℕ} (hv : 2 ≤ v) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ t : ℕ, 2 ≤ t → t ≤ v → |∑ q ∈ Finset.Icc 2 t, a q| ≤ B)
    (hw : ∀ q : ℕ, 2 ≤ q → 0 ≤ w q)
    (hanti : ∀ q : ℕ, 2 ≤ q → w (q + 1) ≤ w q) :
    |∑ q ∈ Finset.Icc 2 v, a q * w q| ≤ B * w 2 := by
  let S (t : ℕ) := ∑ q ∈ Finset.Icc 2 t, a q
  let T (t : ℕ) := ∑ q ∈ Finset.Icc 2 t, a q * w q
  have aux : ∀ t : ℕ, 2 ≤ t → t ≤ v →
      |T t - S t * w t| ≤ B * (w 2 - w t) := by
    intro t
    induction t with
    | zero =>
        intro h _
        omega
    | succ t ih =>
        intro h htv
        rcases eq_or_lt_of_le h with he | hlt
        · rw [← he]
          simp [S, T]
        · have ht : 2 ≤ t := by omega
          have htv' : t ≤ v := by omega
          have hdrop : 0 ≤ w t - w t.succ := sub_nonneg.mpr (hanti t ht)
          have hcost : |S t * (w t - w t.succ)| ≤ B * (w t - w t.succ) := by
            rw [abs_mul, abs_of_nonneg hdrop]
            exact mul_le_mul_of_nonneg_right (ha t ht htv') hdrop
          have hs : S t.succ = a t.succ + S t := prefix_succ a t ht
          have hT : T t.succ = a t.succ * w t.succ + T t :=
            prefix_succ (fun q => a q * w q) t ht
          have step : T t.succ - S t.succ * w t.succ =
              (T t - S t * w t) + S t * (w t - w t.succ) := by
            rw [hs, hT]
            ring
          rw [step]
          refine (abs_add_le _ _).trans ?_
          exact (add_le_add (ih ht htv') hcost).trans_eq (by ring)
  have hlast : |S v * w v| ≤ B * w v := by
    rw [abs_mul, abs_of_nonneg (hw v hv)]
    exact mul_le_mul (ha v hv le_rfl) le_rfl (hw v hv) hB
  change |T v| ≤ B * w 2
  calc
    _ = |(T v - S v * w v) + S v * w v| := by rw [sub_add_cancel]
    _ ≤ |T v - S v * w v| + |S v * w v| := abs_add_le _ _
    _ ≤ B * (w 2 - w v) + B * w v := add_le_add (aux v hv le_rfl) hlast
    _ = _ := by ring

end FrontierPrime.UC
