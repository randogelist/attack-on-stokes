import PreLean.Spine.Admission.PAHVRGrowth
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite

/-!
The index `j` starts at zero, so the first entry has cap `2 ^ n`.
Each fixed entry is eventually bounded when its limit is positive.
The caps alone control all entries beyond a fixed finite prefix.
-/

noncomputable section

open Filter
open scoped Topology

namespace Secondgen.Admission

def ahvrCap (j n : ℕ) : ℝ := (2 : ℝ) ^ (n / (j + 1))

def ahvrCappedEntry (u : ℕ → ℕ → ℝ) (j n : ℕ) : ℝ :=
  (max (ahvrCap j n)⁻¹ (u j n))⁻¹

def ahvrEnvelope (u : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (insert (1 : ℝ) ((Finset.range n).image (fun j => ahvrCappedEntry u j n))).max' (by simp)

theorem ahvrCap_pos (j n : ℕ) : 0 < ahvrCap j n :=
  pow_pos zero_lt_two _

theorem ahvrCappedEntry_le_cap (u : ℕ → ℕ → ℝ) (j n : ℕ) :
    ahvrCappedEntry u j n ≤ ahvrCap j n := by
  unfold ahvrCappedEntry
  have h := inv_anti₀ (inv_pos.mpr (ahvrCap_pos j n)) (le_max_left _ (u j n))
  rwa [inv_inv] at h

theorem ahvrEnvelope_ge_one (u : ℕ → ℕ → ℝ) (n : ℕ) : 1 ≤ ahvrEnvelope u n := by
  unfold ahvrEnvelope
  apply Finset.le_max'
  exact Finset.mem_insert_self _ _

theorem ahvrEnvelope_ge {u : ℕ → ℕ → ℝ} {j n : ℕ} (hj : j < n) :
    ahvrCappedEntry u j n ≤ ahvrEnvelope u n := by
  unfold ahvrEnvelope
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)

theorem ahvrEnvelope_subexponential {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (h : ∀ j, Tendsto (u j) atTop (𝓝 (v j))) (hv : ∀ j, 0 < v j) :
    HasSubexponentialGrowth (ahvrEnvelope u) := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.log 2 / ε)
  have hexp : Tendsto (fun n : ℕ => Real.exp (ε * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)
  have hprefix : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range K,
      ahvrCappedEntry u j n ≤ Real.exp (ε * (n : ℝ)) := by
    apply (eventually_all_finset (Finset.range K)).mpr
    intro j _
    filter_upwards [(h j).eventually_const_lt (half_lt_self (hv j)),
      hexp.eventually_ge_atTop (v j / 2)⁻¹] with n hn hbig
    have hden := hn.le.trans (le_max_right (ahvrCap j n)⁻¹ (u j n))
    exact (inv_anti₀ (half_pos (hv j)) hden).trans hbig
  filter_upwards [hprefix] with n hn
  unfold ahvrEnvelope
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact Real.one_le_exp (mul_nonneg hε.le (Nat.cast_nonneg n))
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  by_cases hj : j < K
  · exact hn j (Finset.mem_range.mpr hj)
  refine (ahvrCappedEntry_le_cap u j n).trans ?_
  apply (Real.log_le_iff_le_exp (ahvrCap_pos j n)).mp
  have hkj : K ≤ j + 1 := (le_of_not_gt hj).trans (Nat.le_succ j)
  have hlog : Real.log 2 ≤ ((j + 1 : ℕ) : ℝ) * ε :=
    (div_le_iff₀ hε).mp (hK.le.trans (Nat.cast_le.mpr hkj))
  have hdiv : ((n / (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.div_mul_le_self _ _)
  unfold ahvrCap
  rw [Real.log_pow]
  calc
    _ ≤ ((n / (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * ε := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdiv hε.le
    _ = _ := mul_comm _ _

end Secondgen.Admission
